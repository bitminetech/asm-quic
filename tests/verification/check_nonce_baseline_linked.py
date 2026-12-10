"""Bind the nonce entry and all direct incoming edges to a sealed runner."""

import hashlib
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

SYMBOL = "quic_nonce"
SIZES = {"x86_64": 46, "arm64": 48, "riscv64": 58}
CALLERS = ["quic_seal", "quic_open"]
CALL_AND_RESUME = {"x86_64": (5, 5), "arm64": (4, 4), "riscv64": (4, 2)}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def disassemble(objdump, artifact, isa, image):
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    lines = code.splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one nonce entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned nonce entry")
    size = SIZES[isa]
    require(len(image) == size + (2 if isa == "riscv64" else 0), "unexpected fetch image size")
    caller = ""
    edges, reached, instructions, leaf_sites = [], bytearray(), {}, []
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
            if isa == "riscv64" and site == entry + 50:
                require(raw == bytes.fromhex("e35307fe") and int(target[1], 16) == entry + 24,
                        "RV64 nonce loop edge differs")
            else:
                require(not entry <= site < entry + size and mnemonic == CALL[isa] and
                        int(target[1], 16) == direct_target(isa, site, raw) == entry,
                        f"unexpected direct edge into nonce at {site:#x}")
                edges.append((caller, site, raw))
        if entry <= site < entry + size:
            require(site == entry + len(reached), "gap in decoded nonce image")
            leaf_sites.append((site - entry, len(raw)))
            reached.extend(raw)
    require(reached == image[:size], "decoded instruction bytes differ from Lean image")
    require([caller for caller, _, _ in edges] == CALLERS, "unexpected nonce caller roster")
    if isa == "riscv64":
        require(instructions.get(entry + size) == b"\x13\x00\x00\x00" and image[size:] == b"\x13\x00",
                "terminal RV64 fetch padding must begin with the checked four-byte NOP")
    return entry, edges, instructions, leaf_sites


def fetch_trace(isa, sites):
    if isa != "riscv64":
        return len(sites), sites
    prefix = [(off, size) for off, size in sites if off < 24]
    body = [(off, size) for off, size in sites if 24 <= off <= 50]
    suffix = [(off, size) for off, size in sites if off > 50]
    retired = prefix + body * 8 + suffix
    granules = []
    for off, size in retired:
        if off % 4 == 0:
            granules.append((off, 4))
        else:
            granules.append((off, 2))
            if size == 4:
                granules.append((off + 2, 2))
    return len(retired), granules


def check(objdump, artifact, target, image, digest, expected_sites):
    os_name, isa = target.split("-")
    entry, edges, instructions, leaf_sites = disassemble(objdump, artifact, isa, image)
    retired, granules = fetch_trace(isa, leaf_sites)
    require(granules == expected_sites, f"decoded fetch granules differ for {target}")
    require(retired == {"x86_64": 14, "arm64": 12, "riscv64": 82}[isa],
            f"retirement count differs for {target}")
    size = SIZES[isa]
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        with tempfile.TemporaryDirectory(prefix="nonce-image-") as scratch:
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
    protected = [(entry, image)]
    calls = []
    for caller, pc, raw in edges:
        continuation = pc + len(raw)
        require(continuation in instructions, f"no decoded continuation at {continuation:#x}")
        resumed = instructions[continuation]
        require((len(raw), len(resumed)) == CALL_AND_RESUME[isa],
                f"unexpected call or continuation size at {pc:#x}")
        require(continuation + len(resumed) <= entry or pc >= entry + len(image),
                f"call or continuation overlaps the nonce image at {pc:#x}")
        protected.extend([(pc, raw), (continuation, resumed)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "displacement": entry - pc,
                      "encoded_displacement": entry - (continuation if isa == "x86_64" else pc),
                      "continuation": hex(continuation),
                      "continuation_bytes": resumed.hex()})
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "format": label, "page_size": page,
            "image_sha256": digest, "calls": calls, "retirements": retired,
            "fetch_granules": [list(site) for site in granules]}
