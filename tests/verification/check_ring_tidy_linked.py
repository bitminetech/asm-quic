#!/usr/bin/env python3
"""Check the ring-tidy body, local branches, calls and continuations."""

import argparse
from contextlib import redirect_stdout
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_linked_leaf import direct_target, macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

SYMBOL = "quic_ring_tidy"
CALLERS = ["quic_drop_space_records", "quic_on_ack", "quic_on_loss_timer"]
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}
ELF_MACHINES = {"x86_64": 62, "arm64": 183, "riscv64": 243}
IMAGE_SHA256 = {
    "x86_64": "a251c4cf05d0e9cac934fd88c179b91f360acdd1e1ccbb3efb1285fe5f69fbff",
    "arm64": "b289c75b6b1071a33cbe22b0cc732cee6b9a318004f69506668bca873e40b471",
    "riscv64": "1fa93899270d59d705eaa5de3f74b5389e35170f419f97230f74091f4004d83f",
}
SITES = {
    "x86_64": [0, 3, 7, 11, 14, 16, 19, 23, 26, 30, 36, 38, 42, 46,
               49, 51, 53, 55, 59, 63, 65],
    "arm64": list(range(0, 72, 4)),
    "riscv64": [0, 2, 4, 6, 8, 12, 14, 16, 18, 20, 22, 24, 26, 30, 32,
                34, 36, 38, 40],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def instructions(objdump, artifact, isa):
    caller = ""
    labels, decoded = {}, {}
    for line in subprocess.check_output([objdump, "-d", artifact], text=True).splitlines():
        if label := LABEL.fullmatch(line):
            caller = label[2]
            labels.setdefault(caller, []).append(int(label[1], 16))
        if inst := INSTRUCTION.fullmatch(line):
            pc, encoding, mnemonic = int(inst[1], 16), inst[2].strip(), inst[3].strip()
            raw = bytes.fromhex(encoding)
            if isa != "x86_64":
                raw = raw[::-1]
            operation, _, args = mnemonic.partition("\t")
            target = TARGET_ADDRESS.search(args) if BRANCHES[isa].fullmatch(operation) else None
            decoded[pc] = (raw, operation, int(target[1], 16) if target else None, caller)
    require(len(labels.get(SYMBOL, [])) == 1, "expected exactly one ring-tidy entry")
    return labels[SYMBOL][0], decoded


def local_branch_target(isa, pc, raw):
    """Decode the branch immediates reached by the pinned ring-tidy body."""
    value = int.from_bytes(raw, "little")

    def signed(x, bits):
        return x - ((x >> (bits - 1)) << bits)

    if isa == "x86_64":
        require(len(raw) == 2 and raw[0] in {0x74, 0x75, 0xeb}, "unrecognized short x86 branch")
        return pc + 2 + signed(raw[1], 8)
    if isa == "arm64":
        require(len(raw) == 4, "unaligned ARM64 branch")
        if value >> 26 == 0b000101:
            return pc + 4 * signed(value & 0x3ffffff, 26)
        require(value & 0xff000010 == 0x54000000 or value >> 24 == 0xb4,
                "unrecognized ARM64 branch")
        return pc + 4 * signed((value >> 5) & 0x7ffff, 19)
    if len(raw) == 4:
        require(value & 0x707f == 0x1063, "unrecognized RV branch")
        imm = (((value >> 31) & 1) << 12) | (((value >> 7) & 1) << 11)
        imm |= (((value >> 25) & 0x3f) << 5) | (((value >> 8) & 0xf) << 1)
        return pc + signed(imm, 13)
    require(len(raw) == 2 and value & 3 == 1, "unrecognized RV compressed branch")
    if value >> 13 in {6, 7}:
        imm = (((value >> 12) & 1) << 8) | (((value >> 10) & 3) << 3)
        imm |= (((value >> 5) & 3) << 6) | (((value >> 3) & 3) << 1) | (((value >> 2) & 1) << 5)
        return pc + signed(imm, 9)
    require(value >> 13 == 5, "unrecognized RV compressed jump")
    imm = (((value >> 12) & 1) << 11) | (((value >> 11) & 1) << 4) | (((value >> 9) & 3) << 8)
    imm |= (((value >> 8) & 1) << 10) | (((value >> 7) & 1) << 6) | (((value >> 6) & 1) << 7)
    imm |= (((value >> 3) & 7) << 1) | (((value >> 2) & 1) << 5)
    return pc + signed(imm, 12)


def check(objdump, artifact, profile, image):
    os_name, isa = profile.split("-")
    entry, decoded = instructions(objdump, artifact, isa)
    require(isa == "x86_64" or entry % 4 == 0, "unaligned linked entry")
    end = entry + len(image)
    sites = [pc for pc in decoded if entry <= pc < end]
    require([pc - entry for pc in sites] == SITES[isa], "unexpected instruction boundaries")
    require(b"".join(decoded[pc][0] for pc in sites) == image, "linked bytes differ")
    branches = []
    for pc in sites:
        raw, op, target, _ = decoded[pc]
        if BRANCHES[isa].fullmatch(op):
            require(target in sites and target == local_branch_target(isa, pc, raw),
                    "unrecognized or escaping branch in ring-tidy body")
            branches.append([pc - entry, target - entry])
    padding = b"\x13\0" if isa == "riscv64" else b""
    protected = [(entry, image + padding)]
    calls = []
    for pc, (raw, op, target, caller) in decoded.items():
        if target is None or not entry <= target < end or entry <= pc < end:
            continue
        encoded = raw.hex() if isa == "x86_64" else raw[::-1].hex()
        require(op == CALL[isa] and target == direct_target(isa, pc, encoded) == entry,
                "unexpected incoming edge")
        resume = pc + len(raw)
        resumed = decoded[resume][0]
        protected.extend([(pc, raw), (resume, resumed)])
        calls.append({"caller": caller, "offset": pc - entry, "bytes": raw.hex(),
                      "continuation_bytes": resumed.hex()})
    require([site["caller"] for site in calls] == CALLERS, "unexpected direct caller roster")
    data = artifact.read_bytes()
    runner = Path(__file__).resolve().parents[1] / "runner"
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "symbol and decoder disagree")
        regions, relocations = macho_ranges(data, objdump, artifact)
        page = 16384 if isa == "arm64" else 4096
    else:
        with tempfile.TemporaryDirectory() as scratch:
            raw = Path(scratch) / "symbol.bin"
            raw.write_bytes(image)
            if os_name == "linux":
                elf = module(runner / "check_put16_arm64_image.py", "tidy_elf")
                elf.check(artifact, raw, digest(raw), SYMBOL, len(image), 0, len(image), ELF_MACHINES[isa])
                regions, relocations = elf_ranges(data, isa)
            else:
                pe = module(runner / "check_put16_arm64_pe.py", "tidy_pe")
                pe.check_image(artifact, raw, digest(raw), SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
        page = 4096
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "branches": branches, "calls": calls, "padding": padding.hex()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("manifest_sha256")
    parser.add_argument("workspace", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    require(digest(args.manifest) == args.manifest_sha256, "manifest SHA-256 mismatch")
    manifest = json.loads(args.manifest.read_text())
    require(manifest["source_commit"] == "4dbfa1c56fd94b7a206ba08b7ee6a6e4c1c59436", "unexpected source revision")
    require(digest(args.objdump) == manifest["tools"]["llvm-objdump"], "objdump SHA-256 mismatch")
    roster = {f"{os_name}-{isa}" for os_name in ("linux", "macos", "windows")
              for isa in ("x86_64", "arm64")} | {"linux-riscv64"}
    require(set(manifest["artifacts"]) == roster, "unexpected target roster")
    evidence = {}
    for profile, record in manifest["artifacts"].items():
        artifact = args.workspace / record["path"]
        require(digest(artifact) == record["sha256"] and artifact.stat().st_size == record["size"],
                f"{profile} runner identity mismatch")
        isa = profile.split("-")[1]
        image = args.images / f"{isa}.bin"
        require(digest(image) == IMAGE_SHA256[isa], f"{profile} image SHA-256 mismatch")
        with redirect_stdout(sys.stderr):
            result = check(args.objdump, artifact, profile, image.read_bytes())
        evidence[profile] = dict(result, image_sha256=digest(image))
    print(json.dumps(evidence, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
