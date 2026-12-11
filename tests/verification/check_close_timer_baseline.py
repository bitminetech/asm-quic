#!/usr/bin/env python3
"""Check the seven development close-timer registrations in an offline sandbox.

The seal, replay tools, ISA models and Expected objects must be supplied
independently of the candidate checkout.
"""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_close_timer_baseline_linked import check  # noqa: E402
from check_get24_baseline import RUNNER, TARGETS, digest_file, digest_tree, kernel_tool, link_expected, require  # noqa: E402

MODELS = {
    "x86_64": ("X86_64", "byteImage", "byteImage", (
        "QuicPTOPeriodUncappedX86_64Invalid", "QuicPTOPeriodUncappedX86_64Full", "QuicPTOPeriodUncappedX86_64Equal",
        "QuicCloseTimerX86_64Prefix", "QuicCloseTimerX86_64Call", "QuicCloseTimerX86_64Suffix",
        "QuicCloseTimerX86_64Equal",
    ), """((List.range Quic.CloseTimer.X86_64.byteImage.length).foldl
      (fun (next, offsets) i =>
        if next = i then
          match Quic.CloseTimer.X86_64.decode (Quic.CloseTimer.X86_64.byteImage.drop i) with
          | some instruction => (i + instruction.len, offsets ++ [i])
          | none => (next, offsets)
        else (next, offsets)) (0, [])).2"""),
    "arm64": ("ARM64", "imageBytes", "imageBytes", (
        "QuicPTOPeriodUncappedARM64Invalid", "QuicPTOPeriodUncappedARM64Success", "QuicPTOPeriodUncappedARM64Equal",
        "QuicCloseTimerARM64Prefix", "QuicCloseTimerARM64Call", "QuicCloseTimerARM64Suffix",
        "QuicCloseTimerARM64Equal",
    ), "(List.range Quic.CloseTimer.ARM64.words.length).map (· * 4)"),
    "riscv64": ("RISCV64", "bytes", "bytes", (
        "RISCV64LinuxRAM", "RISCV64StableRAM", "RISCV64WordRAM", "QuicPTOPeriodUncappedRISCV64Invalid",
        "QuicPTOPeriodUncappedRISCV64Variance", "QuicPTOPeriodUncappedRISCV64Remaining", "QuicPTOPeriodUncappedRISCV64Equal",
        "QuicCloseTimerRISCV64Prefix", "QuicCloseTimerRISCV64Call", "QuicCloseTimerRISCV64SuffixSteps",
        "QuicCloseTimerRISCV64Suffix", "QuicCloseTimerRISCV64Equal",
    ), "Quic.CloseTimer.RISCV64.offsets"),
}
PROFILES = {
    "linux-x86_64": "linuxX86", "macos-x86_64": "macosX86", "windows-x86_64": "windowsX86",
    "linux-arm64": "linuxArm", "macos-arm64": "macosArm", "windows-arm64": "windowsArm",
    "linux-riscv64": "linuxRV",
}
ROSTER = "verification/close-timer-expected-sources.txt"
CHECKERS = (
    "verification/check_close_timer_baseline.py", "verification/check_close_timer_baseline_linked.py",
    "verification/check_pto_period_baseline_linked.py", "verification/check_get24_baseline.py",
    "verification/check_linked_leaf.py", "verification/check_put16_linked.py", "verification/check_vput2_linked.py",
    ROSTER, "runner/check_put16_arm64_image.py", "runner/check_put16_arm64_pe.py",
    "runner/check_rd24_linked.py", "runner/check_scoped_snapshot.py", "runner/lean/CheckScoped.lean",
)
RUNNER_SOURCE = "81f00468a488228a213a9a9c9402c399d1350b00"


def configure_work(args, scratch, model):
    link_expected(args.isa / model, scratch)
    link_expected(args.expected / model, scratch)


def extract(args, scratch, model):
    suffix, image, pto_image, _, retire = MODELS[model]
    root = f"Quic.CloseTimer.{suffix}"
    leaf = f"Quic.PTOPeriodUncapped.{suffix}"
    pto_bytes = (f"{leaf}.{pto_image}" if model != "arm64" else
                 f"({leaf}.words.flatMap fun word => [0, 8, 16, 24].map fun n => UInt8.ofNat ((word >>> n).toNat))")
    src = scratch / "Registration.lean"
    lines = [
        f"import Expected.QuicCloseTimer{suffix}Baseline",
        f'#eval IO.FS.writeBinFile "model.bin" ⟨({root}.{image}).toArray⟩',
        f'#eval IO.FS.writeBinFile "pto.bin" ⟨({pto_bytes}).toArray⟩',
    ]
    for target, profile in PROFILES.items():
        if target.endswith("-" + model):
            lines.append(
                f'#eval IO.FS.writeFile "{target}.txt" (reprStr '
                f'(let s := Quic.CloseTimer.Linked.sites .{profile}; '
                f'(s.timer.toNat, (Quic.CloseTimer.Registered.incoming .{profile}).map '
                f'(fun c => (c.distance, c.call.map UInt8.toNat, c.continuation.map UInt8.toNat)), '
                f's.call.toNat, s.continuation.toNat, s.pto.toNat, ({retire}), '
                f'(Quic.CloseTimer.Registered.fetchTail .{profile}).map UInt8.toNat)))'
            )
    src.write_text("\n".join(lines) + "\n")
    kernel_tool(args.lean_bin, scratch, [args.lean_bin, "-s", "65536", "--trust=0", src])
    return {
        target: ast.literal_eval((scratch / f"{target}.txt").read_text())
        for target in PROFILES if target.endswith("-" + model)
    }


def bind(args, runners, scratch, model, registrations):
    timer = scratch / "model.bin"
    pto = scratch / "pto.bin"
    timer_digest, pto_digest = digest_file(timer), digest_file(pto)
    placements = {}
    records = []
    for target, registration in registrations.items():
        os_name, isa = target.split("-")
        artifact = runners["artifacts"][target]
        path = args.artifact_root / artifact["path"]
        require(path.stat().st_size == artifact["size"] and digest_file(path) == artifact["sha256"],
                f"runner differs for {target}")
        placement = check(args.objdump, path, target, timer.read_bytes(), pto.read_bytes(), pto_digest, registration)
        placements[target] = placement
        prefix = f"Quic.CloseTimer.{MODELS[model][0]}"
        records.append({
            "function": "quic_close_timer", "proof": "equal", "isa": isa, "os": os_name,
            "boundary": placement["format"] + "/core", "source_commit": runners["source_commit"],
            "artifact_sha256": artifact["sha256"], "linked_entry": placement["entry"],
            "runtime_premises": "docs/formal/quic-close-timer.md#entry-and-runtime-premises",
            "call_count": len(placement["calls"]), "image_sha256": timer_digest,
            "expected": f"{prefix}.{os_name.capitalize()}Baseline",
            "theorem": f"{prefix}.{os_name}_baseline_equal",
        })
    return {"timer": timer_digest, "pto": pto_digest}, placements, records


def compile_and_replay(args, scratch, model, records):
    suffix, _, _, prerequisites, _ = MODELS[model]
    baseline = f"QuicCloseTimer{suffix}Baseline"
    expected_module = f"Expected.{baseline}"
    proof_module = f"Proofs.{baseline}"
    modules = (
        "QuicPTOPeriodUncappedLinked", "QuicPTOPeriodUncappedReference", "QuicCloseTimerArithmetic",
        "QuicCloseTimerLinked",
        "QuicCloseTimerBaseline", *prerequisites, baseline,
    )
    lean = args.lean_bin
    for name in modules:
        rel = Path(f"Proofs/{name}.lean")
        source = scratch / rel
        obj = source.with_suffix(".olean")
        require(not source.exists() and not obj.exists() and not obj.is_symlink(),
                f"trusted closure overlaps the provider {name}")
        source.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(args.candidate / "lean" / rel, source)
        kernel_tool(lean, scratch, [lean, "-s", "65536", "--trust=0", "-o", obj, source])
    with tempfile.TemporaryDirectory(prefix=f"close-timer-{model}-kernel-") as checked:
        replay = Path(checked)
        configure_work(args, replay, model)
        for name in modules:
            rel = Path(f"Proofs/{name}.olean")
            shutil.copyfile(scratch / rel, replay / rel)
        for record in records:
            kernel_tool(lean, replay, [lean, "-s", "65536", "--run", RUNNER / "lean" / "CheckScoped.lean",
                                      proof_module, expected_module, record["theorem"], record["expected"]])
        kernel_tool(lean, replay, [lean.with_name("leanchecker"), "--fresh", "-v", proof_module])


def replay(args, seal, runners, model):
    with tempfile.TemporaryDirectory(prefix=f"close-timer-{model}-") as scratch:
        work = Path(scratch)
        configure_work(args, work, model)
        registration = extract(args, work, model)
        images, placements, records = bind(args, runners, work, model, registration)
        if seal is not None:
            require(images == seal["images"][model], f"Lean timer or PTO image differs for {model}")
            require(all(p == seal["placement"][t] for t, p in placements.items()),
                    f"linked placement differs for {model}")
            compile_and_replay(args, work, model, records)
            for record in records:
                print(json.dumps({"validated": "development-baseline", **record}, sort_keys=True), flush=True)
        return model, images, placements


def inputs(args):
    expected_sources = set((HERE.parent / ROSTER).read_text().splitlines())
    with tarfile.open(args.expected_source, "r:") as archive:
        require({m.name for m in archive.getmembers() if m.isfile()} == expected_sources,
                "Expected archive source roster differs")
        for rel in expected_sources:
            require((args.candidate / rel).read_bytes() == archive.extractfile(rel).read(),
                    f"candidate semantic input differs: {rel}")
    return {
        "source_archive_sha256": digest_file(args.expected_source),
        "runners_sha256": digest_file(args.runners),
        "semantic_sources": {rel: digest_file(args.candidate / rel) for rel in expected_sources},
        "checkers": {rel: digest_file(HERE.parent / rel) for rel in CHECKERS},
        "tools": {name: digest_file(args.lean_bin.with_name(name)) for name in ("lean", "leanchecker")},
        "oleans": {model: digest_tree(args.expected / model) for model in MODELS},
        "isa": {model: digest_tree(args.isa / model) for model in MODELS},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("expected-source", "expected", "isa", "candidate", "runners", "artifact-root", "lean-bin", "objdump"):
        parser.add_argument("--" + name, type=lambda p: Path(p).resolve(strict=True), required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--seal", type=Path)
    mode.add_argument("--propose", type=Path, help="write an unsigned seal proposal for independent review")
    parser.add_argument("--seal-sha256")
    args = parser.parse_args()
    seal = None
    if args.seal:
        require(args.seal_sha256 and digest_file(args.seal) == args.seal_sha256,
                "external seal digest mismatch")
        seal = json.loads(args.seal.read_bytes())
    runners = json.loads(args.runners.read_bytes())
    require(runners["source_commit"] == RUNNER_SOURCE and runners["build_class"] == "development",
            "unexpected integrated runner source or class")
    require(set(runners["artifacts"]) == TARGETS, "expected exactly seven registered runners")
    require(digest_file(args.objdump) == runners["tools"]["llvm-objdump"], "objdump digest differs")
    fixed_inputs = inputs(args)
    if seal:
        require(all(seal[name] == value for name, value in fixed_inputs.items()), "trusted inputs differ from seal")
    with ThreadPoolExecutor(max_workers=len(MODELS)) as executor:
        jobs = [executor.submit(replay, args, seal, runners, model) for model in MODELS]
        results = [job.result() for job in jobs]
    if args.propose:
        fixed_inputs["images"] = {model: image for model, image, _ in results}
        fixed_inputs["placement"] = {target: p for _, _, placements in results for target, p in placements.items()}
        args.propose.write_text(json.dumps(fixed_inputs, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"quic_close_timer baseline check failed: {exc}")
