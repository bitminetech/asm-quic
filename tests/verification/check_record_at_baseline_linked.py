"""Bind the record lookup entry and all direct incoming edges to a sealed runner."""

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

SYMBOL = "quic_record_at"
SIZES = {"x86_64": 41, "arm64": 48, "riscv64": 42}
CALLERS = [
    "quic_record_sent", "quic_ring_tidy", "quic_drop_space_records",
    "quic_on_ack", "quic_detect_loss", "quic_crypto_unacked",
]
CALL_LENGTH = {"x86_64": 5, "arm64": 4, "riscv64": 4}
CALL = {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}


def disassemble(objdump, artifact, isa, image, retire_sites):
    code = subprocess.check_output([objdump, "-d", artifact], text=True)
    lines = code.splitlines()
    entries = [int(m[1], 16) for line in lines if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(entries) == 1, "expected exactly one record lookup entry")
    entry = entries[0]
    require(isa == "x86_64" or entry % 4 == 0, "misaligned record lookup entry")
    size = SIZES[isa]
    require(len(image) == size, "unexpected fetch image size")
    caller = ""
    edges, reached, retired, instructions = [], bytearray(), [], {}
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
            require(not entry <= site < entry + size and mnemonic == CALL[isa] and
                    int(target[1], 16) == direct_target(isa, site, raw) == entry,
                    f"unexpected direct edge into record lookup at {site:#x}")
            edges.append((caller, site, raw))
        if entry <= site < entry + size:
            require(site == entry + len(reached), "gap in decoded record lookup image")
            retired.append(site - entry)
            reached.extend(raw)
    require(reached == image, "decoded instruction bytes differ from Lean image")
    require(retired == retire_sites, "decoded instruction positions differ from Lean")
    require([caller for caller, _, _ in edges] == CALLERS, "unexpected record lookup caller roster")
    return entry, edges, instructions


def check(objdump, artifact, target, image, digest, linked_entry, incoming, retire_sites, fetch_sites):
    os_name, isa = target.split("-")
    entry, edges, instructions = disassemble(objdump, artifact, isa, image, retire_sites)
    require(entry == linked_entry, "linked entry differs from the Lean registration")
    size = SIZES[isa]
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        with tempfile.TemporaryDirectory(prefix="reset-acknowledgment-image-") as scratch:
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
    padding = bytes.fromhex("1300") if isa == "riscv64" else b""
    require(max(off + width for off, width in fetch_sites) == len(image) + len(padding),
            "fetch extent differs from registered image and padding")
    protected = [(entry, image + padding)]
    calls = []
    for (caller, pc, raw), (offset, call, resume) in zip(edges, incoming, strict=True):
        continuation = pc + len(raw)
        require(continuation in instructions, f"no decoded continuation at {continuation:#x}")
        resumed = instructions[continuation]
        require(pc == entry + offset and len(raw) == CALL_LENGTH[isa] and raw == bytes(call) and resumed == bytes(resume),
                f"unexpected call or continuation bytes at {pc:#x}")
        require(continuation + len(resumed) <= entry or pc >= entry + len(image) + len(padding),
                f"call or continuation overlaps the record lookup image at {pc:#x}")
        protected.extend([(pc, raw), (continuation, resumed)])
        calls.append({"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                      "displacement": entry - pc,
                      "encoded_displacement": entry - (continuation if isa == "x86_64" else pc),
                      "continuation": hex(continuation),
                      "continuation_bytes": resumed.hex()})
    check_ranges(data, regions, relocations, protected, page)
    return {"entry": hex(entry), "format": label, "page_size": page,
            "image_sha256": digest, "calls": calls, "retire_sites": retire_sites,
            "fetch_sites": [list(site) for site in fetch_sites], "terminal_padding": padding.hex()}
