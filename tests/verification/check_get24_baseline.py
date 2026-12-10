#!/usr/bin/env python3
"""Replay the seven quic_get24 equal claims against an external seal.

Run with the reviewed driver, checker, expected tree and pinned tools on
read-only mounts. Candidate Lean elaboration requires a disposable offline
sandbox which prevents child processes from surviving elaboration. Runtime loader, memory and timing premises remain external.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RUNNER = HERE.parent / "runner"
sys.path.insert(0, str(RUNNER))
from check_scoped_snapshot import digest_file, digest_tree  # noqa: E402

MODELS = {
    "arm64": ("ARM64", "ARM64", "imageBytes", ["QuicGet24ARM64", "QuicGet24ARM64Equal"]),
    "x86_64": ("X86", "X86_64", "byteImage", ["QuicGet24X86_64", "QuicGet24X86Trace", "QuicGet24X86Equal"]),
    "riscv64": ("RV", "RISCV64", "bytes", [
        "RISCV64LinuxRAM", "RISCV64StableRAM", "RISCV64WordRAM", "QuicGet24RISCV64",
        "QuicGet24RISCV64Call", "QuicGet24RISCV64Equal", "QuicGet24RISCV64Trace",
    ]),
}
TARGETS = {
    "linux-x86_64", "windows-x86_64", "macos-x86_64",
    "linux-arm64", "windows-arm64", "macos-arm64", "linux-riscv64",
}
CHECKERS = (
    "verification/check_get24_baseline.py", "verification/check_linked_leaf.py",
    "verification/check_x86_llvm_binding.py", "verification/get24-x86_64-llvm23.json",
    "runner/check_put16_arm64_image.py", "runner/check_put16_arm64_pe.py",
    "runner/check_scoped_snapshot.py", "runner/lean/CheckScoped.lean",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bind(args, seal, runners, model, image, prefix):
    digest = digest_file(image)
    require(digest == seal["images"][model], f"Lean image differs for {model}")
    binding = []
    for target in sorted(TARGETS):
        os_name, isa = target.split("-")
        if isa != model:
            continue
        output = subprocess.check_output([
            sys.executable, "-I", HERE / "check_linked_leaf.py",
            "--manifest", args.runners, "--manifest-sha256", seal["runners_sha256"],
            "--artifact-root", args.artifact_root, "--target", target, "--image", image,
            "--image-sha256", digest, "--symbol", "quic_get24", "--caller", "quic_tls_feed",
            "--objdump", args.objdump,
        ], text=True)
        placement = json.loads(output.splitlines()[-1])
        require(placement == seal["placement"][target], f"linked caller/entry differs for {target}")
        if isa != "x86_64":
            require(int(placement["entry"], 16) % 4 == 0, f"entry is not word-aligned for {target}")
        binding.append({
            "function": "quic_get24", "proof": "equal", "isa": model, "os": os_name,
            "boundary": placement["format"] + "/core", "source_commit": runners["source_commit"],
            "artifact_sha256": runners["artifacts"][target]["sha256"],
            "linked_entry": placement["entry"], "linked_call": placement["call_site"],
            "expected": f"{prefix}.{os_name.capitalize()}Expected",
            "theorem": f"{prefix}.{os_name}_equal",
        })
    if model == "x86_64":
        artifact = runners["artifacts"]["linux-x86_64"]
        mapping = HERE / "get24-x86_64-llvm23.json"
        command = [sys.executable, "-I", HERE / "check_x86_llvm_binding.py", "--linked"]
        for name, path, pin in (
            ("object", args.artifact_root / artifact["path"], artifact["sha256"]),
            ("image", image, digest),
            ("mapping", mapping, seal["checkers"]["verification/get24-x86_64-llvm23.json"]),
            ("objdump", args.objdump, runners["tools"]["llvm-objdump"]),
            ("nm", args.nm, runners["tools"]["llvm-nm"]),
        ):
            command.extend([f"--{name}", path, f"--{name}-sha256", pin])
        subprocess.run(command, check=True)
    return binding


def link_expected(trusted, work):
    for original in trusted.rglob("*"):
        if original.is_file():
            path = work / original.relative_to(trusted)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to(original)


def kernel_tool(lean, work, command):
    env = {"PATH": str(lean.parent) + ":/usr/bin:/bin", "HOME": str(work), "LEAN_PATH": str(work)}
    subprocess.run(command, cwd=work, env=env, check=True)


def replay(args, seal, runners, model):
    suffix, namespace, image_name, prerequisites = MODELS[model]
    trusted = (args.trusted / model).resolve(strict=True)
    require(digest_tree(trusted) == seal["oleans"][model], f"trusted olean closure differs for {model}")
    expected_module = f"Expected.QuicGet24{suffix}Baseline"
    proof_module = f"Proofs.QuicGet24{suffix}Baseline"
    prefix = f"Quic.Get24.{namespace}"
    lean = args.lean_bin.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix=f"quic-get24-{model}-") as scratch:
        temp = Path(scratch)
        # Lean selects the first matching root namespace. The elaborator
        # and the independent replay each need a complete logical root.
        link_expected(trusted, temp)

        def run(*command):
            kernel_tool(lean, temp, command)

        extract = temp / "Image.lean"
        extract.write_text(f'import {expected_module}\n'
                           f'#eval IO.FS.writeBinFile "model.bin" ⟨{prefix}.{image_name}.toArray⟩\n')
        run(lean, extract)
        records = bind(args, seal, runners, model, temp / "model.bin", prefix)
        candidate = [*prerequisites, "QuicGet24Contract", f"QuicGet24{suffix}Baseline"]
        for module in candidate:
            rel = Path("Proofs") / f"{module}.lean"
            source = temp / rel
            obj = source.with_suffix(".olean")
            require(not obj.exists() and not obj.is_symlink(), f"trusted tree contains candidate {module}")
            require(not source.exists() and not source.is_symlink(), f"trusted tree contains candidate source {module}")
            source.write_bytes((args.candidate / "lean" / rel).read_bytes())
            run(lean, "-j", "1", "-t", "0", "-o", obj, source)
        require(digest_tree(trusted) == seal["oleans"][model], "expected tree changed during elaboration")
        with tempfile.TemporaryDirectory(prefix=f"quic-get24-{model}-replay-") as checked:
            replay_root = Path(checked)
            link_expected(trusted, replay_root)
            # Discard the elaboration namespace. Import only the proof objects,
            # with expected declarations freshly sourced from the external tree.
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
    for name in ("seal", "trusted", "candidate", "runners", "artifact-root", "lean-bin", "objdump", "nm"):
        parser.add_argument("--" + name, type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--seal-sha256", required=True)
    args = parser.parse_args()
    require(digest_file(args.seal) == args.seal_sha256, "external seal digest mismatch")
    seal = json.loads(args.seal.read_bytes())
    require(digest_file(args.runners) == seal["runners_sha256"], "external linked manifest digest mismatch")
    runners = json.loads(args.runners.read_bytes())
    require(set(runners["artifacts"]) == TARGETS, "expected exactly the seven registered target profiles")
    for rel in CHECKERS:
        require(digest_file(HERE.parent / rel) == seal["checkers"][rel], f"checker differs: {rel}")
    for rel, digest in seal["semantic_sources"].items():
        require(digest_file(args.candidate / rel) == digest, f"candidate semantic input differs: {rel}")
    for model in MODELS:
        replay(args, seal, runners, model)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"quic_get24 baseline check failed: {exc}")
