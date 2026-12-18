#!/usr/bin/env python3
"""Check quic_copy's independently sealed bytes and incoming linked calls."""

import argparse
from collections import Counter
from contextlib import redirect_stdout
import json
from pathlib import Path
import re
import sys
import subprocess
import tempfile

from check_linked_leaf import direct_target, macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_ring_tidy_linked import CALL, ELF_MACHINES, digest
from check_ring_tidy_linked import local_branch_target as noncopy_branch_target
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS


SOURCE = "2dfe5f7e66e50b551fc616572f9c8e57bafe4be6"
MANIFEST = "a264e89898f0ad51850c8f641efa9b0796d08069c4bcd0ce5a914008c677faaa"
IMAGE_DIGEST = {
    "x86_64": "5d85582a07accaafef7186daf664e956e188a90757f417ac8765f4ddad05b9f8",
    "arm64": "bc3356b00497c467bc2c25407f0fa4fadfb3a5e315f17004070c322ebbaaddaa",
    "riscv64": "911bde99bca40b592b7507f9edb84dc908265e04d6e2e19db097eb06caa46933",
}
OFFSETS = {
    "x86_64": [0, 3, 5, 10],
    "arm64": list(range(0, 56, 4)),
    "riscv64": [0, 2, 6, 8, 10, 12, 16, 18, 20, 22, 24, 26, 28, 30, 34, 38, 40, 42, 44, 46, 48],
}
BRANCH_EDGES = {
    "x86_64": [],
    "arm64": [[8, 28], [24, 4], [28, 48], [44, 28]],
    "riscv64": [[8, 28], [12, 28], [26, 12], [28, 46], [44, 28]],
}
SYMBOL = "quic_copy"
SOURCE_ROOT = Path(__file__).resolve().parents[2]


def source_callers(isa):
    # Count guarded macro calls and direct calls on known aligned spans.
    roster = Counter()
    for path in (SOURCE_ROOT / "asm" / "core" / isa).glob("*.s"):
        if path.name.startswith("."):
            continue
        source = path.read_text()
        for match in re.finditer(
            r"^(?:LOCAL_)?FUNCTION\s+(\w+)[^\n]*\n(.*?)^END_FUNCTION\s+\1\b",
            source, re.M | re.S,
        ):
            name, body = match.groups()
            count = len(re.findall(r"^\s*(?:\d+:\s*)?(?:COPY_BYTES\b|(?:call|bl)\s+quic_copy\b)", body, re.M))
            if count:
                roster[name] += count
    return roster


def copy_instructions(objdump, artifact, isa):
    caller = ""
    entries, decoded = [], {}
    for line in subprocess.check_output([objdump, "-d", artifact], text=True).splitlines():
        if label := LABEL.fullmatch(line):
            caller = label[2]
            if caller == SYMBOL:
                entries.append(int(label[1], 16))
        if instruction := INSTRUCTION.fullmatch(line):
            pc = int(instruction[1], 16)
            raw = bytes.fromhex(instruction[2])
            if isa != "x86_64":
                raw = raw[::-1]
            operation, _, args = instruction[3].strip().partition("\t")
            target = TARGET_ADDRESS.search(args) if BRANCHES[isa].fullmatch(operation) else None
            decoded[pc] = (raw, operation, int(target[1], 16) if target else None, caller)
    require(len(entries) == 1, "expected exactly one quic_copy entry")
    return entries[0], decoded


def branch_target(isa, pc, raw):
    if isa == "riscv64" and len(raw) == 4:
        word = int.from_bytes(raw, "little")
        require(word & 0x707f == 0x6063, "expected RV unsigned lower-than branch")
        immediate = ((word >> 31) << 12) | (((word >> 7) & 1) << 11)
        immediate |= (((word >> 25) & 0x3f) << 5) | (((word >> 8) & 0xf) << 1)
        return pc + (immediate ^ 4096) - 4096
    return noncopy_branch_target(isa, pc, raw)


def check(objdump, artifact, profile, image):
    os_name, isa = profile.split("-")
    entry, decoded = copy_instructions(objdump, artifact, isa)
    end = entry + len(image)
    sites = [pc for pc in decoded if entry <= pc < end]
    require([pc - entry for pc in sites] == OFFSETS[isa], "unexpected instruction offsets")
    require(b"".join(decoded[pc][0] for pc in sites) == image, "linked instructions differ")
    branches = []
    for pc in sites:
        raw, op, target, _ = decoded[pc]
        if BRANCHES[isa].fullmatch(op):
            require(target in sites and target == branch_target(isa, pc, raw),
                    "unexpected local branch target")
            branches.append([pc - entry, target - entry])
    require(branches == BRANCH_EDGES[isa], "unexpected copy control flow")
    padding = b"\x01\0" if isa == "riscv64" else b""
    protected = [(entry, image + padding)]
    calls = []
    for pc, (raw, op, target, caller) in decoded.items():
        if target is None or not entry <= target < end or entry <= pc < end:
            continue
        encoded = raw.hex() if isa == "x86_64" else raw[::-1].hex()
        require(op == CALL[isa] and target == direct_target(isa, pc, encoded) == entry,
                "unexpected incoming edge")
        continuation = decoded[pc + len(raw)][0]
        protected.extend([(pc, raw), (pc + len(raw), continuation)])
        calls.append({"caller": caller, "offset": pc - entry, "bytes": raw.hex(),
                      "continuation_bytes": continuation.hex()})
    actual = Counter(call["caller"].removeprefix("_") for call in calls)
    expected = source_callers(isa)
    require(actual == expected, f"unexpected call sites: excess {actual - expected}, missing {expected - actual}")
    data = artifact.read_bytes()
    runner = SOURCE_ROOT / "tests" / "runner"
    if os_name == "macos":
        machine = {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa]
        info = macho(artifact, image, SYMBOL, machine, objdump)
        require(int(info["address"], 16) == entry, "symbol and disassembler address differ")
        regions, relocations = macho_ranges(data, objdump, artifact)
    else:
        with tempfile.TemporaryDirectory() as scratch:
            raw = Path(scratch) / "symbol.bin"
            raw.write_bytes(image)
            if os_name == "linux":
                elf = module(runner / "check_put16_arm64_image.py", "copy_elf")
                elf.check(artifact, raw, digest(raw), SYMBOL, len(image), 0, len(image), ELF_MACHINES[isa])
                regions, relocations = elf_ranges(data, isa)
            else:
                pe = module(runner / "check_put16_arm64_pe.py", "copy_pe")
                pe.check_image(artifact, raw, digest(raw), SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
    page = 16384 if profile == "macos-arm64" else 4096
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "branches": branches, "calls": calls, "fetch_padding": padding.hex()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    require(digest(args.manifest) == MANIFEST, "manifest SHA-256 differs")
    manifest = json.loads(args.manifest.read_text())
    require(manifest["source_commit"] == SOURCE, "unexpected source revision")
    require(digest(args.objdump) == manifest["tools"]["llvm-objdump"], "objdump SHA-256 differs")
    roster = {f"{os_name}-{isa}" for os_name in ("linux", "macos", "windows")
              for isa in ("x86_64", "arm64")} | {"linux-riscv64"}
    require(set(manifest["artifacts"]) == roster, "unexpected target roster")
    evidence = {}
    for profile, record in manifest["artifacts"].items():
        artifact = args.workspace / record["path"]
        require(digest(artifact) == record["sha256"] and artifact.stat().st_size == record["size"],
                f"{profile} runner identity differs")
        image = args.images / (profile.split("-")[1] + ".bin")
        require(digest(image) == IMAGE_DIGEST[profile.split("-")[1]], "image SHA-256 differs")
        with redirect_stdout(sys.stderr):
            evidence[profile] = check(args.objdump, artifact, profile, image.read_bytes())
    print(json.dumps(evidence, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
