"""Bind the sealed leaf image and every direct incoming edge in one runner."""

from collections import Counter
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from check_linked_leaf import direct_target, macho, module, require
from check_put16_linked import check_ranges, elf_ranges, macho_ranges, pe_ranges


SYMBOL = "quic_put24"
CALLERS = {
    "quic_cert_message": 3, "quic_cv_message": 1, "quic_client_hello": 1,
    "quic_server_hello": 1, "quic_server_flight": 1,
}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$")
LABEL = re.compile(r"^([a-f0-9]+) <([^>]+)>:$")
DIRECT = re.compile(r"^(\S+)\s+0x([a-f0-9]+)(?:\s|$)")


def disassemble(objdump, artifact, isa, image, callers=CALLERS, *, symbol_name=SYMBOL):
    text = subprocess.check_output([objdump, "-d", artifact], text=True)
    labels = [m for line in text.splitlines() if (m := LABEL.fullmatch(line)) and m[2] == symbol_name]
    require(len(labels) == 1, "expected one leaf entry")
    entry = int(labels[0][1], 16)
    alignment = 1 if isa == "x86_64" else 4
    require(entry % alignment == 0, "misaligned leaf entry")
    require(symbol_name in {SYMBOL, "quic_get24"}, "unregistered leaf")
    # Put24 includes two bytes from the following NOP in its final RV64 fetch.
    # Get24 ends exactly at its last aligned word.
    size = len(image) - (2 if isa == "riscv64" and symbol_name == SYMBOL else 0)
    edges, reached = [], bytearray()
    caller = ""
    for line in text.splitlines():
        label = LABEL.fullmatch(line)
        if label:
            caller = label[2]
            continue
        record = INSTRUCTION.fullmatch(line)
        if not record:
            continue
        site, raw, assembly = int(record[1], 16), record[2].strip(), record[3].strip()
        operand = DIRECT.match(assembly)
        if operand and entry <= int(operand[2], 16) < entry + len(image):
            require(operand[1] == {"x86_64": "callq", "arm64": "bl", "riscv64": "jal"}[isa],
                    f"unexpected direct edge into leaf at {site:#x}")
            require(int(operand[2], 16) == direct_target(isa, site, raw) == entry,
                    f"call does not target the first leaf byte at {site:#x}")
            encoded = bytes.fromhex(raw) if isa == "x86_64" else int(raw, 16).to_bytes(4, "little")
            edges.append((caller, site, encoded))
        if entry <= site < entry + size:
            require(site == entry + len(reached), "gap in decoded leaf image")
            encoding = bytes.fromhex(raw) if isa == "x86_64" else int(raw, 16).to_bytes(len(raw) // 2, "little")
            reached.extend(encoding)
    require(reached == image[:size], "decoded instruction bytes differ from Lean image")
    require(Counter(caller for caller, _, _ in edges) == callers, "unexpected leaf caller roster")
    return entry, size, edges


def check(objdump, artifact, target, image, digest, callers=CALLERS, *, symbol_name=SYMBOL):
    os_name, isa = target.split("-")
    entry, size, edges = disassemble(objdump, artifact, isa, image, callers, symbol_name=symbol_name)
    root = Path(__file__).resolve().parents[1] / "runner"
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, symbol_name, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        import hashlib
        with tempfile.TemporaryDirectory(prefix="put24-linked-image-") as scratch:
            symbol = Path(scratch) / "symbol.bin"
            symbol.write_bytes(image[:size])
            symbol_digest = hashlib.sha256(image[:size]).hexdigest()
            if os_name == "linux":
                elf = module(root / "check_put16_arm64_image.py", "leaf_elf")
                elf.check(artifact, symbol, symbol_digest, symbol_name, size, 0, size,
                          {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
                regions, relocations = elf_ranges(data, isa)
                label, page = "ELF", 4096
            else:
                pe = module(root / "check_put16_arm64_pe.py", "leaf_pe")
                pe.check_image(artifact, symbol, symbol_digest, symbol_name, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
                label, page = "PE", 4096
    check_ranges(data, regions, relocations, [(entry, image), *((pc, raw) for _, pc, raw in edges)], page)
    return {"entry": hex(entry), "format": label, "image_sha256": digest,
            "calls": [{"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                       "continuation": hex(pc + len(raw))} for caller, pc, raw in edges]}
