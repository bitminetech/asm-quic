#!/usr/bin/env python3
"""Replay the seven packet number decoder baselines against independently configured seals.

Use a disposable offline CI sandbox. The reviewed tools, artifact manifest and
semantic dependencies must come from read-only mounts outside candidate control.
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

from check_get24_baseline import (  # noqa: E402
    RUNNER, TARGETS, digest_file, digest_tree, kernel_tool, link_expected, require,
)
from check_pn_decode_baseline_linked import check  # noqa: E402


MODELS = {
    "arm64": ("ARM64", "ARM64Fixed", "byteImage", ["Proofs/QuicPNDecodeARM64Fixed"]),
    "x86_64": ("X86", "X86_64Fixed", "byteImage", ["Proofs/QuicPNDecodeX86_64Fixed"]),
    "riscv64": ("RV", "RISCV64Fixed", "bytes", [
        "Proofs/RISCV64LinuxRAM", "Proofs/RISCV64StableRAM", "Proofs/RISCV64WordRAM",
        "Expected/QuicPNDecodeRISCV64Fixed", "Proofs/QuicPNDecodeRISCV64FixedDecode",
        "Proofs/QuicPNDecodeRISCV64Fixed", "Proofs/QuicPNDecodeRISCV64Arithmetic",
        "Proofs/QuicPNDecodeRISCV64ALU",
    ]),
}
CHECKERS = (
    "verification/check_pn_decode_baseline.py", "verification/check_pn_decode_baseline_linked.py",
    "verification/check_get24_baseline.py", "verification/check_linked_leaf.py",
    "verification/check_put16_linked.py", "verification/check_vput2_linked.py",
    "runner/check_put16_arm64_image.py", "runner/check_put16_arm64_pe.py",
    "runner/check_rd24_linked.py", "runner/check_scoped_snapshot.py", "runner/lean/CheckScoped.lean",
)

SEMANTIC_SOURCES = {
    "lean/Expected/QuicPut24Contract.lean",
    "lean/Expected/QuicPNDecodeContract.lean",
    "lean/Expected/QuicPNDecodeX86Baseline.lean",
    "lean/Expected/QuicPNDecodeARM64Baseline.lean",
    "lean/Expected/QuicPNDecodeRVBaseline.lean",
    "lean/Models/QuicPNDecodeARM64Fixed.lean",
    "lean/Models/QuicPNDecodeRISCV64Fixed.lean",
    "lean/Models/QuicPNDecodeX86_64Fixed.lean",
    "lean/Models/RISCV64LinuxRAM.lean",
    "lean/Models/RISCV64StableRAM.lean",
    "lean/Models/RISCV64WordRAM.lean",
    "lean/Proofs/Baseline.lean",
    "lean/Reference/QuicPNDecode.lean",
    "lean/Requirements/QuicPNDecodeARM64Fixed.lean",
    "lean/Requirements/QuicPNDecodeRISCV64Fixed.lean",
    "lean/Requirements/QuicPNDecodeX86_64Fixed.lean",
}


PROFILE = {
    "linux-arm64": "linuxArm", "windows-arm64": "windowsArm", "macos-arm64": "macosArm",
    "linux-x86_64": "linuxX86", "windows-x86_64": "windowsX86", "macos-x86_64": "macosX86",
    "linux-riscv64": "linuxRV",
}


def extract_registration(lean, temp, expected_module, prefix, image_name, model):
    extract = temp / "Image.lean"
    roster = ""
    for target, profile in PROFILE.items():
        if target.endswith(f"-{model}"):
            roster += (
                f'#eval IO.FS.writeFile "{target}.txt" (reprStr '
                f'((Quic.PNDecode.Registered.linkedEntry .{profile}).toNat, '
                f'(Quic.PNDecode.Registered.incoming .{profile}).map (fun s => '
                f'(s.offset, s.call.map UInt8.toNat, s.continuation.map UInt8.toNat)), '
                f'Quic.PNDecode.Registered.retireSites .{profile}, '
                f'Quic.PNDecode.Registered.fetchSites .{profile}, '
                f'(Quic.PNDecode.Registered.terminalPadding .{profile}).map UInt8.toNat))\n'
            )
    extract.write_text(f'import {expected_module}\n'
                       f'#eval IO.FS.writeBinFile "model.bin" ⟨{prefix}.{image_name}.toArray⟩\n'
                       + roster)
    kernel_tool(lean, temp, [lean, extract])
    registrations = {
        target: ast.literal_eval((temp / f"{target}.txt").read_text())
        for target in PROFILE if target.endswith(f"-{model}")
    }
    return temp / "model.bin", registrations


def bind(args, seal, runners, model, prefix, image, registrations):
    digest = digest_file(image)
    placements, records = {}, []
    for target in sorted(TARGETS):
        os_name, isa = target.split("-")
        if isa != model:
            continue
        artifact = runners["artifacts"][target]
        path = args.artifact_root / artifact["path"]
        require(path.stat().st_size == artifact["size"] and digest_file(path) == artifact["sha256"],
                f"runner digest differs for {target}")
        placement = check(args.objdump, path, target, image.read_bytes(), digest, *registrations[target])
        placements[target] = placement
        records.append({
            "function": "quic_pn_decode", "proof": "equal", "isa": model, "os": os_name,
            "boundary": placement["format"] + "/core", "source_commit": runners["source_commit"],
            "artifact_sha256": artifact["sha256"], "linked_entry": placement["entry"],
            "runtime_premises": "docs/formal/quic-pn-decode.md#entry-and-runtime-premises",
            "call_count": len(placement["calls"]), "image_sha256": digest,
            "expected": f"{prefix}.{os_name.capitalize()}Expected",
            "theorem": f"{prefix}.{os_name}_equal",
        })
    return placements, records


def replay(args, seal, runners, model):
    suffix, namespace, image_name, prerequisites = MODELS[model]
    trusted = (args.trusted / model).resolve(strict=True)
    require(digest_tree(trusted) == seal["oleans"][model], f"trusted olean closure differs for {model}")
    baseline = f"QuicPNDecode{suffix}Baseline"
    expected_module = f"Expected.{baseline}"
    proof_module = f"Proofs.{baseline}"
    prefix = f"Quic.PNDecode.{namespace}"
    lean = args.lean_bin
    candidate = ["Proofs/QuicPut24Contract", "Proofs/QuicPNDecodeContract",
                 "Proofs/QuicPNDecodeReference", *prerequisites, f"Proofs/{baseline}"]
    with tempfile.TemporaryDirectory(prefix=f"quic-pn-decode-{model}-") as scratch:
        temp = Path(scratch)
        link_expected(trusted, temp)
        image, registrations = extract_registration(lean, temp, expected_module, prefix, image_name, model)
        require(digest_file(image) == seal["images"][model], f"Lean image differs for {model}")
        placements, records = bind(args, seal, runners, model, prefix, image, registrations)
        require(all(placement == seal["placement"][target] for target, placement in placements.items()),
                f"linked entry or incoming call differs for {model}")
        for module in candidate:
            rel = Path(f"{module}.lean")
            source = temp / rel
            obj = source.with_suffix(".olean")
            require(not obj.exists() and not obj.is_symlink(), f"trusted tree contains candidate {module}")
            require(not source.exists() and not source.is_symlink(), f"trusted tree contains candidate source {module}")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes((args.candidate / "lean" / rel).read_bytes())
            kernel_tool(lean, temp, [lean, "-j", "1", "-t", "0", "-o", obj, source])
        require(digest_tree(trusted) == seal["oleans"][model], "expected tree changed during elaboration")
        with tempfile.TemporaryDirectory(prefix=f"quic-pn-decode-{model}-replay-") as checked:
            replay_root = Path(checked)
            link_expected(trusted, replay_root)
            for module in candidate:
                rel = Path(f"{module}.olean")
                obj = temp / rel
                require(obj.is_file() and not obj.is_symlink(), f"invalid candidate object {rel}")
                require(not (replay_root / rel).exists(), f"candidate overlaps expected tree {rel}")
                shutil.copyfile(obj, replay_root / rel)
            for record in records:
                kernel_tool(lean, replay_root, [
                    lean, "--run", RUNNER / "lean" / "CheckScoped.lean", proof_module,
                    expected_module, record["theorem"], record["expected"],
                ])
            kernel_tool(lean, replay_root, [lean.with_name("leanchecker"), "--fresh", "-v", proof_module])
        for record in records:
            print(json.dumps({"validated": "development-baseline", **record}, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("seal", "expected-source", "trusted", "candidate", "runners", "artifact-root", "lean-bin", "objdump"):
        parser.add_argument("--" + name, type=lambda p: Path(p).resolve(strict=True), required=True)
    parser.add_argument("--seal-sha256", required=True)
    args = parser.parse_args()
    require(digest_file(args.seal) == args.seal_sha256, "external seal digest mismatch")
    seal = json.loads(args.seal.read_bytes())
    require(digest_file(args.runners) == seal["runners_sha256"], "external runner manifest digest mismatch")
    runners = json.loads(args.runners.read_bytes())
    require(runners["source_commit"] == "99c3dd5aed0950ea16baee24416c7f1e6c0a5e85",
            "unexpected integrated runner source")
    require(set(runners["artifacts"]) == TARGETS, "expected exactly the seven registered target profiles")
    require(digest_file(args.objdump) == runners["tools"]["llvm-objdump"], "objdump digest differs")
    for tool in ("lean", "leanchecker"):
        require(digest_file(args.lean_bin.with_name(tool)) == seal["tools"][tool], f"tool digest differs for {tool}")
    for rel in CHECKERS:
        require(digest_file(HERE.parent / rel) == seal["checkers"][rel], f"checker differs: {rel}")
    require(set(seal["semantic_sources"]) == SEMANTIC_SOURCES, "incomplete expected source seal")
    require(digest_file(args.expected_source) == seal["source_archive_sha256"], "expected archive digest mismatch")
    with tarfile.open(args.expected_source, "r:") as archive:
        members = archive.getmembers()
        require({m.name for m in members if m.isfile()} == SEMANTIC_SOURCES,
                "expected archive source roster differs")
        for rel, digest in seal["semantic_sources"].items():
            source = archive.extractfile(rel).read()
            require(digest_file(args.candidate / rel) == digest and (args.candidate / rel).read_bytes() == source,
                    f"candidate semantic input differs: {rel}")
    with ThreadPoolExecutor(max_workers=len(MODELS)) as pool:
        jobs = [pool.submit(replay, args, seal, runners, model) for model in MODELS]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"quic_pn_decode baseline check failed: {exc}")
