#!/usr/bin/env python3
"""Replay the quic_space development proof using sealed Expected archives.

Run from a reviewed checkout in an offline worker with read-only trusted
artifacts, ISA models and tools. Keep the candidate checkout separate.
"""

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

from check_get24_baseline import RUNNER, kernel_tool, require


EXPECTED = {
    "arm64": "1967a0c3a589a60a0131cd19007e66a62999f455917022ff864fa4f4aa8640e1",
    "x86_64": "c1f958e7857f3951529a2f97fa2023af04b744e722a69aecb3d10c941030d118",
    "riscv64": "3387044b3f8912b5e7fa6ab55a61e2c1321490cf33457f0cc0e3a090f5f57ccb",
}
MODELS = {
    "arm64": ("arm64-f237434", "ARM64", "ARM64", ("Arm64",), (
        "Requirements/QuicRd8ARM64", "Proofs/QuicRd8ARM64",
    )),
    "x86_64": ("x86-3a1ce9d", "X86", "X86_64", ("X86",), (
        "Reference/QuicRd8", "Requirements/QuicRd8", "Models/QuicRd8X86_64",
        "Requirements/QuicRd8X86_64", "Proofs/QuicRd8X86_64",
    )),
    "riscv64": ("riscv64-4d891dd", "RV", "RISCV64", (
        "LeanRV64D", "Sail", "Sail.olean",
    ), (
        "Proofs/RISCV64LinuxRAM", "Proofs/RISCV64StableRAM", "Proofs/RISCV64WordRAM",
    )),
}
TOOLS = {
    "lean": "3e0d0d3d801675359f2d4cf9815bfdb417b20b92fdd9d48b3b14c95bbae28bbf",
    "leanchecker": "1f389d542a5107452022674e0006ad8bca843584e2229e6a14793117788bbee3",
}


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def extract(trusted, work, isa, only=None):
    archive = trusted / f"{isa}-expected-modules.tar"
    require(digest(archive) == EXPECTED[isa], f"wrong Expected archive for {isa}")
    with tarfile.open(archive) as file:
        members = file.getmembers()
        if only:
            members = [member for member in members if member.name.startswith(only)]
        file.extractall(work, members, filter="data")


def replay(args, work, binding):
    isa = args.isa
    model, suffix, namespace, imports, dependencies = MODELS[isa]
    objects = args.root / "trusted" / f"put24-{model}" / "oleans"
    seals = args.root / "trusted" / "space-final-expected-352057c"
    extract(seals, work, isa)
    if isa == "x86_64":
        extract(seals, work, "arm64", "./EthLib/")
    sealed_files = {f: digest(f) for f in work.rglob("*") if f.is_file()}
    for name in imports:
        (work / name).symlink_to((objects / name).resolve(strict=True))

    def run(*command):
        kernel_tool(args.lean_bin, work, command)

    run(args.lean_bin, binding)
    for module in ("Proofs/QuicPut24Contract", "Proofs/QuicSpaceContract",
                   *dependencies, f"Proofs/QuicSpace{suffix}"):
        obj = work / (module + ".olean")
        require(not obj.exists(), f"proof module overlaps trusted input: {module}")
        obj.parent.mkdir(parents=True, exist_ok=True)
        source = args.candidate / "lean" / (module + ".lean")
        run(args.lean_bin, "--root", args.candidate / "lean", "-o", obj, source)
    require(all(digest(path) == pin for path, pin in sealed_files.items()), "Expected objects changed")

    component = f"QuicSpace{suffix}"
    prefix = f"Quic.Space.{namespace}"
    targets = ("Linux",) if isa == "riscv64" else ("Linux", "Windows", "Macos")
    for os_name in targets:
        run(args.lean_bin, "--run", RUNNER / "lean" / "CheckScoped.lean",
            f"Proofs.{component}", f"Expected.{component}",
            f"{prefix}.{os_name.lower()}_equal", f"{prefix}.{os_name}Expected")
    run(args.lean_bin.with_name("leanchecker"), "--fresh", f"Proofs.{component}")
    print(f"PASS fresh kernel Proofs.{component}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isa", required=True, choices=MODELS)
    for name in ("root", "candidate", "lean-bin", "objdump"):
        parser.add_argument(f"--{name}", required=True, type=lambda p: Path(p).resolve(strict=True))
    args = parser.parse_args()
    for tool, pin in TOOLS.items():
        require(digest(args.lean_bin.with_name(tool)) == pin, f"wrong executable for {tool}")
    with tempfile.TemporaryDirectory(prefix=f"quic-space-{args.isa}-") as scratch:
        work = Path(scratch)
        binding = work / "CheckSpaceLinked.lean"
        linked = work / "linked.json"
        with linked.open("w") as output:
            subprocess.run([
                sys.executable, Path(__file__).with_name("check_space_linked.py"),
                args.root, args.objdump, "--lean-binding", binding,
            ], stdout=output, check=True)
        replay(args, work, binding)


if __name__ == "__main__":
    main()
