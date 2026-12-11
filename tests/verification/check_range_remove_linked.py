"""Check the range-removal symbol, direct edges, and static RX mappings for seven sealed runners."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_linked_leaf import macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges
from check_vput2_linked import BRANCHES, INSTRUCTION, LABEL, TARGET_ADDRESS

RUNNER = Path(__file__).resolve().parents[1] / "runner"
sys.path.insert(0, str(RUNNER))
from check_rd24_linked import direct_target, encoded_bytes  # noqa: E402

SYMBOL = "quic_range_remove"
SIZES = {"x86_64": 77, "arm64": 92, "riscv64": 64}
RETIRE = {
    "x86_64": [0, 4, 7, 11, 13, 16, 18, 22, 26, 29, 31, 34, 38, 41, 44, 48, 52, 56, 59, 61, 64, 68, 70, 71, 76],
    "arm64": list(range(0, 92, 4)),
    "riscv64": [0, 2, 4, 6, 10, 14, 18, 22, 26, 30, 32, 36, 40, 44, 48, 50, 52, 54, 56, 58, 60, 62],
}
INTERNAL_BRANCHES = {
    "x86_64": [(11, 71), (16, 71), (29, 61), (59, 22)],
    "arm64": [(12, 84), (20, 84), (36, 68), (64, 28)],
    "riscv64": [(6, 60), (10, 60), (22, 52), (50, 18)],
}
# The sealed model's external-action projection treats these decoded forms as
# ordinary retirement. Control transfers other than return stay in the leaf.
ORDINARY = {
    "x86_64": {"movq", "cmpq", "ja", "jae", "leaq", "shlq", "addq", "jmp", "decq", "xorl", "retq", "movl"},
    "arm64": {"ldr", "cmp", "b.hi", "b.hs", "add", "stur", "mov", "b", "sub", "str", "ret"},
    "riscv64": {"ld", "li", "bltu", "bgeu", "addi", "slli", "add", "sd", "mv", "j", "ret"},
}
LEAF_BRANCH = {"x86_64": {"ja", "jae", "jmp"}, "arm64": {"b", "b.hi", "b.hs"},
               "riscv64": {"bltu", "bgeu", "j"}}
CALLERS = ["quic_recv_pn"]
CALL_LENGTH = {"x86_64": 5, "arm64": 4, "riscv64": 4}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def disassemble(objdump, artifact, isa, image):
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    lines = code.splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one range removal entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned range removal entry")
    size = SIZES[isa]
    require(len(image) == size, "unexpected fetch image size")
    caller = ""
    edges, internal, reached, retired, instructions = [], [], bytearray(), [], {}
    for line in lines:
        if label := LABEL.fullmatch(line):
            caller = label[2]
        if not (m := INSTRUCTION.fullmatch(line)):
            continue
        site, asm = int(m[1], 16), m[3].strip()
        encoding = m[2].strip()
        raw = bytes.fromhex(encoding) if " " in encoding else encoded_bytes(encoding, isa)
        instructions[site] = raw
        mnemonic, _, operand = asm.partition("\t")
        target = TARGET_ADDRESS.search(operand) if BRANCHES[isa].fullmatch(mnemonic) else None
        if target and entry <= int(target[1], 16) < entry + len(image):
            destination = int(target[1], 16)
            if entry <= site < entry + size:
                require(mnemonic != CALL[isa], "unexpected call inside leaf")
                internal.append((site - entry, destination - entry))
            else:
                require(mnemonic == CALL[isa] and destination == direct_target(isa, site, raw) == entry,
                        f"unexpected direct edge into range removal at {site:#x}")
                edges.append((caller, site, raw))
        if entry <= site < entry + size:
            require(mnemonic in ORDINARY[isa], f"unexpected instruction form in range removal at {site:#x}")
            if mnemonic in LEAF_BRANCH[isa]:
                require(target and entry <= int(target[1], 16) < entry + size,
                        f"branch leaves range removal at {site:#x}")
            require(site == entry + len(reached), "gap in decoded range removal image")
            retired.append(site - entry)
            reached.extend(raw)
    require(reached == image, "decoded instruction bytes differ from Lean image")
    require(retired == RETIRE[isa], "decoded instruction positions differ")
    require(internal == INTERNAL_BRANCHES[isa], "unexpected internal direct branches")
    require([caller for caller, _, _ in edges] == CALLERS, "unexpected range removal caller roster")
    return entry, edges, instructions


def check(objdump, artifact, target, image, digest):
    os_name, isa = target.split("-")
    entry, edges, instructions = disassemble(objdump, artifact, isa, image)
    size = SIZES[isa]
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        with tempfile.TemporaryDirectory(prefix="range-remove-image-") as scratch:
            symbol = Path(scratch) / "symbol.bin"
            symbol.write_bytes(image[:size])
            symbol_digest = hashlib.sha256(image[:size]).hexdigest()
            if os_name == "linux":
                elf = module(RUNNER / "check_put16_arm64_image.py", "leaf_elf")
                elf.check(artifact, symbol, symbol_digest, SYMBOL, size, 0, size,
                          {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
                regions, relocations = elf_ranges(data, isa)
                label, page = "ELF", 4096
            else:
                pe = module(RUNNER / "check_put16_arm64_pe.py", "leaf_pe")
                pe.check_image(artifact, symbol, symbol_digest, SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
                label, page = "PE", 4096
    # The final RV compressed pair occupies bytes 60–63. A four-byte
    # aligned fetch at 60 or a halfword fetch at 62 stays inside the symbol.
    protected = [(entry, image)]
    calls = []
    for caller, pc, raw in edges:
        continuation = pc + len(raw)
        require(continuation in instructions, f"no decoded continuation at {continuation:#x}")
        resumed = instructions[continuation]
        require(len(raw) == CALL_LENGTH[isa], "unexpected call encoding width")
        require(continuation + len(resumed) <= entry or pc >= entry + size,
                "call or continuation overlaps the range-removal image")
        protected.extend([(pc, raw), (continuation, resumed)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "displacement": entry - pc,
                      "encoded_displacement": entry - (continuation if isa == "x86_64" else pc),
                      "continuation": hex(continuation),
                      "continuation_bytes": resumed.hex()})
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "format": label, "page_size": page,
            "image_sha256": digest, "calls": calls, "retire_sites": RETIRE[isa],
            "internal_branches": INTERNAL_BRANCHES[isa]}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact_root", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("images", type=Path)
    parser.add_argument("objdump", type=Path)
    args = parser.parse_args()
    require(digest(args.manifest) == "7b3f8aef52ef75169cc26c2ec7725d724daecab3d266fff0f18ef7b36bda9658",
            "unexpected independent runner manifest")
    manifest = json.loads(args.manifest.read_text())
    require(digest(args.objdump) == manifest["tools"]["llvm-objdump"], "unexpected LLVM decoder")
    image_seals = {
        "x86_64": "11099a41543f8e9af11ab77325227ea1dba7a3bfa419a0f83018c8032b5c20d7",
        "arm64": "97bdd0a14424b26b42afe569ea485eb11b0d6e5a91685d5aaf38d935cfa35c3c",
        "riscv64": "543b04c9aac2320e47e966c0cfde930369f5a74d2f123aaf40b5b76aa919ce25",
    }
    results = {}
    for target, metadata in sorted(manifest["artifacts"].items()):
        _, isa = target.split("-")
        artifact = args.artifact_root / metadata["path"]
        image = args.images / (isa + ".bin")
        require(digest(artifact) == metadata["sha256"] and artifact.stat().st_size == metadata["size"],
                f"unexpected runner identity for {target}")
        require(digest(image) == image_seals[isa], f"unexpected image digest for {isa}")
        results[target] = check(args.objdump, artifact, target, image.read_bytes(), image_seals[isa])
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
