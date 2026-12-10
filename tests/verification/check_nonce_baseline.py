#!/usr/bin/env python3
"""Replay the seven Nonce baselines against independently configured seals.

Use a disposable offline CI sandbox. The reviewed tools, artifact manifest and
semantic dependencies must come from read-only mounts outside candidate control.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tarfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from check_get24_baseline import (  # noqa: E402
    RUNNER, TARGETS, digest_file, digest_tree, kernel_tool, link_expected, require,
)
from check_nonce_baseline_linked import check  # noqa: E402


MODELS = {
    "arm64": ("ARM64", "ARM64", "imageBytes", "linuxArm", ["QuicNonceReference", "QuicNonceARM64"]),
    "x86_64": ("X86", "X86_64", "byteImage", "linuxX86", [
        "QuicNonceReference", "QuicRingFreeX86_64", "QuicRingFreeX86_64Equal",
        "QuicNonceX86_64Prefix", "QuicNonceX86_64",
    ]),
    "riscv64": ("RV", "RISCV64", "fetchImage", "linuxRV", [
        "QuicNonceReference", "RISCV64LinuxRAM", "RISCV64StableRAM", "RISCV64WordRAM",
        "QuicNonceRISCV64RAM", "QuicNonceRISCV64Decode", "QuicNonceRISCV64Effects",
        "QuicNonceRISCV64Entry", "QuicNonceRISCV64Setup", "QuicNonceRISCV64Store",
        "QuicNonceRISCV64ALU", "QuicNonceRISCV64LoopSites", "QuicNonceRISCV64Path",
        "QuicNonceRISCV64Prefix", "QuicNonceRISCV64Iteration", "QuicNonceRISCV64Memory",
        "QuicNonceRISCV64",
    ]),
}
CHECKERS = (
    "verification/check_nonce_baseline.py", "verification/check_nonce_baseline_linked.py",
    "verification/check_get24_baseline.py", "verification/check_linked_leaf.py",
    "verification/check_put16_linked.py", "verification/check_vput2_linked.py",
    "verification/check_x86_llvm_binding.py", "verification/nonce-x86_64-llvm23.json",
    "runner/check_put16_arm64_image.py", "runner/check_put16_arm64_pe.py",
    "runner/check_rd24_linked.py", "runner/check_scoped_snapshot.py", "runner/lean/CheckScoped.lean",
)
SEMANTIC_SOURCES = {
    "lean/Expected/QuicNonceARM64Baseline.lean",
    "lean/Expected/QuicNonceContract.lean",
    "lean/Expected/QuicNonceRVBaseline.lean",
    "lean/Expected/QuicNonceX86Baseline.lean",
    "lean/Expected/QuicPut24Contract.lean",
    "lean/Models/QuicNonceARM64.lean",
    "lean/Models/QuicNonceRISCV64.lean",
    "lean/Models/QuicNonceRISCV64RAM.lean",
    "lean/Models/QuicNonceX86_64.lean",
    "lean/Models/QuicRingFreeX86_64.lean",
    "lean/Models/QuicVlenARM64.lean",
    "lean/Models/RISCV64LinuxRAM.lean",
    "lean/Models/RISCV64StableRAM.lean",
    "lean/Models/RISCV64WordRAM.lean",
    "lean/Proofs/Baseline.lean",
    "lean/Reference/QuicNonce.lean",
    "lean/Reference/QuicRingFree.lean",
    "lean/Requirements/QuicNonceARM64.lean",
    "lean/Requirements/QuicNonceRISCV64.lean",
    "lean/Requirements/QuicNonceX86_64.lean",
    "lean/Requirements/QuicRingFreeX86_64Equal.lean",
}
ETHLIB_SOURCES = {
    "EthLib/Base/ByteOrder.lean",
    "EthLib/Networking/Quic/Protection.lean",
    "EthLib/Networking/Quic/Varint.lean",
}

def bind(args, seal, runners, model, prefix, image, expected_sites):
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
        placement = check(args.objdump, path, target, image.read_bytes(), digest, expected_sites)
        placements[target] = placement
        records.append({
            "function": "quic_nonce", "proof": "equal", "isa": model, "os": os_name,
            "boundary": placement["format"] + "/core", "source_commit": runners["source_commit"],
            "artifact_sha256": artifact["sha256"], "linked_entry": placement["entry"],
            "runtime_premises": "docs/formal/quic-nonce.md#entry-and-runtime-premises",
            "call_count": len(placement["calls"]), "image_sha256": digest,
            "expected": f"{prefix}.{os_name.capitalize()}Expected",
            "theorem": f"{prefix}.{os_name}_equal",
        })
    if model == "x86_64":
        artifact = runners["artifacts"]["linux-x86_64"]
        mapping = HERE / "nonce-x86_64-llvm23.json"
        command = [sys.executable, "-I", HERE / "check_x86_llvm_binding.py", "--linked"]
        for name, path, pin in (
            ("object", args.artifact_root / artifact["path"], artifact["sha256"]),
            ("image", image, digest),
            ("mapping", mapping, seal["checkers"]["verification/nonce-x86_64-llvm23.json"]),
            ("objdump", args.objdump, runners["tools"]["llvm-objdump"]),
            ("nm", args.nm, runners["tools"]["llvm-nm"]),
        ):
            command.extend([f"--{name}", path, f"--{name}-sha256", pin])
        subprocess.run(command, check=True)
    return placements, records


def replay(args, seal, runners, model):
    suffix, namespace, image_name, profile, prerequisites = MODELS[model]
    trusted = (args.trusted / model).resolve(strict=True)
    require(digest_tree(trusted) == seal["oleans"][model], f"trusted olean closure differs for {model}")
    baseline = f"QuicNonce{suffix}Baseline"
    expected_module = f"Expected.{baseline}"
    proof_module = f"Proofs.{baseline}"
    prefix = f"Quic.Nonce.{namespace}"
    lean = args.lean_bin
    candidate = ["QuicPut24Contract", "QuicNonceContract", *prerequisites, baseline]
    with tempfile.TemporaryDirectory(prefix=f"quic-nonce-{model}-") as scratch:
        temp = Path(scratch)
        link_expected(trusted, temp)
        extract = temp / "Image.lean"
        extract.write_text(f'import {expected_module}\n'
                           f'#eval IO.FS.writeBinFile "model.bin" ⟨{prefix}.{image_name}.toArray⟩\n'
                           '#eval IO.FS.writeFile "sites.txt" (String.intercalate "\\n" '
                           f'((Quic.Nonce.Registered.fetchSites .{profile}).map '
                           '(fun (off, width) => s!"{off} {width}")))\n')
        kernel_tool(lean, temp, [lean, extract])
        image = temp / "model.bin"
        require(digest_file(image) == seal["images"][model], f"Lean image differs for {model}")
        sites = [tuple(map(int, line.split())) for line in (temp / "sites.txt").read_text().splitlines()]
        placements, records = bind(args, seal, runners, model, prefix, image, sites)
        require(all(placement == seal["placement"][target] for target, placement in placements.items()),
                f"linked entry or incoming call differs for {model}")
        for module in candidate:
            rel = Path("Proofs") / f"{module}.lean"
            source = temp / rel
            obj = source.with_suffix(".olean")
            require(not obj.exists() and not obj.is_symlink(), f"trusted tree contains candidate {module}")
            require(not source.exists() and not source.is_symlink(), f"trusted tree contains candidate source {module}")
            source.write_bytes((args.candidate / "lean" / rel).read_bytes())
            kernel_tool(lean, temp, [lean, "-j", "1", "-t", "0", "-o", obj, source])
        require(digest_tree(trusted) == seal["oleans"][model], "expected tree changed during elaboration")
        with tempfile.TemporaryDirectory(prefix=f"quic-nonce-{model}-replay-") as checked:
            replay_root = Path(checked)
            link_expected(trusted, replay_root)
            for module in candidate:
                rel = Path("Proofs") / f"{module}.olean"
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
    for name in ("seal", "expected-source", "trusted", "candidate", "runners", "artifact-root", "lean-bin", "objdump", "nm"):
        parser.add_argument("--" + name, type=lambda p: Path(p).resolve(strict=True), required=True)
    parser.add_argument("--seal-sha256", required=True)
    parser.add_argument("--isa", choices=MODELS, help="replay one ISA in an isolated worker")
    args = parser.parse_args()
    require(digest_file(args.seal) == args.seal_sha256, "external seal digest mismatch")
    seal = json.loads(args.seal.read_bytes())
    require(digest_file(args.runners) == seal["runners_sha256"], "external runner manifest digest mismatch")
    runners = json.loads(args.runners.read_bytes())
    require(set(runners["artifacts"]) == TARGETS, "expected exactly the seven registered target profiles")
    for tool, path in (("llvm-objdump", args.objdump), ("llvm-nm", args.nm)):
        require(digest_file(path) == runners["tools"][tool], f"tool digest differs for {tool}")
    for tool in ("lean", "leanchecker"):
        require(digest_file(args.lean_bin.with_name(tool)) == seal["tools"][tool], f"tool digest differs for {tool}")
    for rel in CHECKERS:
        require(digest_file(HERE.parent / rel) == seal["checkers"][rel], f"checker differs: {rel}")
    require(set(seal["semantic_sources"]) == SEMANTIC_SOURCES, "incomplete expected source seal")
    for rel, digest in seal["semantic_sources"].items():
        require(digest_file(args.candidate / rel) == digest, f"candidate semantic input differs: {rel}")
    require(digest_file(args.expected_source) == seal["expected_source_sha256"], "expected source archive differs")
    require(set(seal["ethlib_sources"]) == ETHLIB_SOURCES, "incomplete ETHLIB source seal")
    with tarfile.open(args.expected_source, "r:") as source:
        for rel, digest in (seal["semantic_sources"] | seal["ethlib_sources"]).items():
            member = source.getmember(rel)
            require(member.isfile() and hashlib.sha256(source.extractfile(member).read()).hexdigest() == digest,
                    f"sealed source differs: {rel}")
    for model in ([args.isa] if args.isa else MODELS):
        replay(args, seal, runners, model)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"quic_nonce baseline check failed: {exc}")
