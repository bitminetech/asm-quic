"""Check the range-insertion symbol, direct edges, and static RX mappings for seven sealed runners."""

import argparse
from contextlib import redirect_stdout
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

SYMBOL = "quic_range_insert"
SIZES = {"x86_64": 106, "arm64": 128, "riscv64": 88}
RETIRE = {
    "x86_64": [0, 4, 7, 11, 13, 16, 18, 22, 24, 28, 30, 33, 36, 39, 42, 44,
               47, 51, 54, 58, 62, 66, 70, 73, 75, 79, 82, 86, 90, 93, 97, 99, 100, 105],
    "arm64": list(range(0, 128, 4)),
    "riscv64": [0, 2, 4, 6, 10, 14, 18, 22, 24, 26, 30, 32, 36, 40, 42,
                46, 50, 54, 58, 60, 62, 66, 68, 72, 76, 78, 80, 82, 84, 86],
}
INTERNAL_BRANCHES = {
    "x86_64": [(11, 100), (16, 100), (22, 97), (28, 33), (42, 75), (73, 39)],
    "arm64": [(12, 120), (20, 120), (28, 112), (36, 44), (60, 92), (88, 56)],
    "riscv64": [(6, 84), (10, 84), (14, 80), (18, 24), (32, 62), (60, 32)],
}
LEAF_BRANCH = {
    "x86_64": {"ja", "je", "jb", "jbe", "jmp"},
    "arm64": {"b", "b.hi", "b.eq", "b.lo", "b.ls"},
    "riscv64": {"bltu", "beq", "bgeu", "j"},
}
ORDINARY = {
    "x86_64": LEAF_BRANCH["x86_64"] | {"movq", "cmpq", "shlq", "addq", "decq", "incq", "xorl", "retq", "movl"},
    "arm64": LEAF_BRANCH["arm64"] | {"ldr", "ldur", "cmp", "add", "mov", "sub", "str", "ret"},
    "riscv64": LEAF_BRANCH["riscv64"] | {"ld", "li", "addi", "slli", "add", "sd", "mv", "ret"},
}
CALLERS = ["quic_recv_pn"]
CALL_LENGTH = {"x86_64": 5, "arm64": 4, "riscv64": 4}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}

# Both insertion paths prepare the arguments in this shared caller suffix.
CALLER_SETUP = {
    "x86_64": "488b742410eb05488b74240848897424104c896c24184c89e7488d742410488d542418",
    "arm64": "ed0319aa02000014ed0318aaed3300f9f63700f9e00315aae1830191e2a30191",
    "riscv64": "de8e11a0da8ef6f8d2fc4e858c18b018",
}
CONTINUATION = {
    "x86_64": "31c0eb05",
    "arm64": "5f0300f903000014",
    "riscv64": "23300c0021a0",
}



def disassemble(objdump, artifact, isa, image):
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    lines = code.splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one range insertion entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned range insertion entry")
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
                        f"unexpected direct edge into range insertion at {site:#x}")
                edges.append((caller, site, raw))
        if entry <= site < entry + size:
            require(mnemonic in ORDINARY[isa], f"unexpected instruction form in range insertion at {site:#x}")
            if mnemonic in LEAF_BRANCH[isa]:
                require(target and entry <= int(target[1], 16) < entry + size,
                        f"branch leaves range insertion at {site:#x}")
            require(site == entry + len(reached), "gap in decoded range insertion image")
            retired.append(site - entry)
            reached.extend(raw)
    require(reached == image, "decoded instruction bytes differ from Lean image")
    require(retired == RETIRE[isa], "decoded instruction positions differ")
    require(internal == INTERNAL_BRANCHES[isa], "unexpected internal direct branches")
    require([caller for caller, _, _ in edges] == CALLERS, "unexpected range insertion caller roster")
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
        with tempfile.TemporaryDirectory(prefix="range-insert-image-") as scratch:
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
    # The final RV compressed pair occupies bytes 84–87. A four-byte
    # aligned fetch at 84 or a halfword fetch at 86 stays inside the symbol.
    protected = [(entry, image)]
    calls = []

    def decoded_span(start, size):
        raw, pc = bytearray(), start
        while len(raw) < size:
            require(pc in instructions, f"no decoded caller instruction at {pc:#x}")
            raw.extend(instructions[pc])
            pc += len(instructions[pc])
        require(len(raw) == size, "caller span ends inside an instruction")
        return bytes(raw)

    for caller, pc, raw in edges:
        continuation = pc + len(raw)
        setup = bytes.fromhex(CALLER_SETUP[isa])
        resumed = bytes.fromhex(CONTINUATION[isa])
        setup_start = pc - len(setup)
        require(len(raw) == CALL_LENGTH[isa], "unexpected call encoding width")
        require(continuation + len(resumed) <= entry or setup_start >= entry + size,
                "caller span overlaps the range-insertion image")
        require(decoded_span(setup_start, len(setup)) == setup, "caller setup differs")
        require(decoded_span(continuation, len(resumed)) == resumed, "caller continuation differs")
        protected.extend([(setup_start, setup + raw + resumed)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "displacement": entry - pc,
                      "encoded_displacement": entry - (continuation if isa == "x86_64" else pc),
                      "setup": hex(setup_start), "setup_bytes": setup.hex(),
                      "continuation": hex(continuation), "continuation_bytes": resumed.hex()})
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
    require(digest(args.manifest) == "3cdde7acf80cd00dda4de80b6ac3cf39d6d7e3cd7cb3ecf06e975f6dad09c0e0",
            "unexpected independent runner manifest")
    manifest = json.loads(args.manifest.read_text())
    require(digest(args.objdump) == manifest["tools"]["llvm-objdump"], "unexpected LLVM decoder")
    image_seals = {
        "x86_64": "4badcfb6819c841a74fc3c03deeb2b535090b549f705b9c2f0d4d0d1a47efb95",
        "arm64": "48c07707e945ad9f5d49f42b11e362357ab039f4c20a34dca5092b3c5f05e5e3",
        "riscv64": "c2184cbe158d03cd6bc12000a3542f46d029fc095695ca9b8732d3c51a71580d",
    }
    results = {}
    for target, metadata in sorted(manifest["artifacts"].items()):
        _, isa = target.split("-")
        artifact = args.artifact_root / metadata["path"]
        image = args.images / (isa + ".bin")
        require(digest(artifact) == metadata["sha256"] and artifact.stat().st_size == metadata["size"],
                f"unexpected runner identity for {target}")
        require(digest(image) == image_seals[isa], f"unexpected image digest for {isa}")
        with redirect_stdout(sys.stderr):
            results[target] = check(args.objdump, artifact, target, image.read_bytes(), image_seals[isa])
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
