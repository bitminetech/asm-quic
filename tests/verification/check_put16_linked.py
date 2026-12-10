"""Bind the sealed Put16 image and every direct incoming edge in one runner."""

from collections import Counter
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from check_linked_leaf import direct_target, macho, module, require


SYMBOL = "quic_put16"
CALLERS = {"quic_client_hello": 11, "quic_server_hello": 11, "quic_server_flight": 3}
INSTRUCTION = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f ]+)\t(.+)$")
LABEL = re.compile(r"^([a-f0-9]+) <([^>]+)>:$")
DIRECT = re.compile(r"^(\S+)\s+0x([a-f0-9]+)(?:\s|$)")


def disassemble(objdump, artifact, isa, image):
    text = subprocess.check_output([objdump, "-d", artifact], text=True)
    labels = [m for line in text.splitlines() if (m := LABEL.fullmatch(line)) and m[2] == SYMBOL]
    require(len(labels) == 1, "expected one Put16 entry")
    entry = int(labels[0][1], 16)
    alignment = 1 if isa == "x86_64" else 4
    require(entry % alignment == 0, "misaligned Put16 entry")
    # RV64 includes two bytes from the following NOP in its final aligned fetch.
    size = len(image) - (2 if isa == "riscv64" else 0)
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
                    f"unexpected direct edge into Put16 at {site:#x}")
            require(int(operand[2], 16) == direct_target(isa, site, raw) == entry,
                    f"call does not target the first Put16 byte at {site:#x}")
            encoded = bytes.fromhex(raw) if isa == "x86_64" else int(raw, 16).to_bytes(4, "little")
            edges.append((caller, site, encoded))
        if entry <= site < entry + size:
            require(site == entry + len(reached), "gap in decoded Put16 image")
            encoding = bytes.fromhex(raw) if isa == "x86_64" else int(raw, 16).to_bytes(len(raw) // 2, "little")
            reached.extend(encoding)
    require(reached == image[:size], "decoded instruction bytes differ from Lean image")
    require(Counter(caller for caller, _, _ in edges) == CALLERS, "unexpected Put16 caller roster")
    return entry, size, edges


def check_ranges(data, regions, relocations, needed, page_size):
    for address, raw in needed:
        end = address + len(raw)
        backing = [off + address - base for base, size, off, flags, _ in regions
                   if base <= address and end <= base + size and flags == "rx"]
        require(len(backing) == 1 and data[backing[0]:backing[0] + len(raw)] == raw,
                f"missing unique RX file mapping for {address:#x}")
        page_start = address // page_size * page_size
        page_end = (end + page_size - 1) // page_size * page_size
        require(all("w" not in flags or base >= page_end or base + memsize <= page_start
                    for base, _, _, flags, memsize in regions),
                f"writable alias on a protected text page at {address:#x}")
        require(all(target + width <= address or target >= end for target, width in relocations),
                f"relocation overlaps protected text at {address:#x}")


def elf_ranges(data, isa):
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    regions, relocations = [], []
    for i in range(header[10]):
        kind, flags, off, base, _, file_size, mem_size, _ = struct.unpack_from(
            "<IIQQQQQQ", data, header[5] + i * header[9])
        require(kind not in (2, 3), "unmodeled ELF dynamic loader or interpreter")
        if kind == 1:
            mode = "".join(c for c, bit in (("r", 4), ("w", 2), ("x", 1)) if flags & bit)
            require(off + file_size <= len(data) and file_size <= mem_size, "bad ELF mapping")
            regions.append((base, file_size, off, mode, mem_size))
    for i in range(header[12]):
        _, kind, _, _, off, size, _, _, _, entsize = struct.unpack_from(
            "<IIQQQQIIQQ", data, header[6] + i * header[11])
        require(kind != 19, "unmodeled ELF RELR relocations")
        if kind not in (4, 9):
            continue
        require(entsize == (24 if kind == 4 else 16) and size % entsize == 0
                and off + size <= len(data), "bad ELF relocation section")
        for pos in range(off, off + size, entsize):
            target, info = struct.unpack_from("<QQ", data, pos)
            kind = info & 0xffffffff
            if kind:
                require(kind == {"x86_64": 37, "arm64": 1032, "riscv64": 58}[isa],
                        "unmodeled ELF relocation")
                relocations.append((target, 8))
    return regions, relocations


def pe_ranges(data):
    pe, = struct.unpack_from("<I", data, 0x3c)
    _, count, _, _, _, opt_size, _ = struct.unpack_from("<HHIIIHH", data, pe + 4)
    opt = pe + 24
    base, = struct.unpack_from("<Q", data, opt + 24)
    regions = []
    for i in range(count):
        _, size, rva, raw, off, _, _, nreloc, _, flags = struct.unpack_from(
            "<8sIIIIIIHHI", data, opt + opt_size + 40 * i)
        mode = "".join(c for c, bit in (("r", 30), ("w", 31), ("x", 29)) if flags & (1 << bit))
        require(not nreloc, "unexpected linked COFF relocation records")
        regions.append((base + rva, min(size, raw), off, mode, max(size, raw)))
    reloc_rva, reloc_size = struct.unpack_from("<II", data, opt + 112 + 5 * 8)
    start = [off + base + reloc_rva - address for address, size, off, _, _ in regions
             if address <= base + reloc_rva and base + reloc_rva + reloc_size <= address + size]
    relocations = []
    if reloc_size:
        require(len(start) == 1, "PE relocation table outside unique section")
        pos, limit = start[0], start[0] + reloc_size
        while pos < limit:
            page, size = struct.unpack_from("<II", data, pos)
            require(size >= 8 and size % 2 == 0 and pos + size <= limit, "bad PE relocation block")
            for location in range(pos + 8, pos + size, 2):
                word, = struct.unpack_from("<H", data, location)
                require(word >> 12 in (0, 10), "unmodeled PE relocation")
                if word >> 12 == 10:
                    relocations.append((base + page + (word & 4095), 8))
            pos += size
    directories, = struct.unpack_from("<I", data, opt + 108)
    require(directories >= 14 and opt_size >= 112 + 8 * directories, "incomplete PE directories")
    iat, iat_size = struct.unpack_from("<II", data, opt + 112 + 12 * 8)
    if iat_size:
        relocations.append((base + iat, iat_size))
    require(struct.unpack_from("<II", data, opt + 112 + 13 * 8) == (0, 0),
            "unmodeled PE delay imports")
    return regions, relocations


def macho_ranges(data, objdump, artifact):
    ncmds, = struct.unpack_from("<I", data, 16)
    pos, regions = 32, []
    for _ in range(ncmds):
        cmd, length = struct.unpack_from("<II", data, pos)
        if cmd == 0x19:
            _, base, size, off, raw, maxp, initp = struct.unpack_from("<16sQQQQii", data, pos + 8)
            flags = "".join(c for c, bit in (("r", 1), ("w", 2), ("x", 4)) if initp & bit)
            if maxp & 2 and "w" not in flags:
                flags += "w"
            regions.append((base, raw, off, flags, size))
        pos += length
    # The shared Mach-O verifier checks the exact output grammar and table roster.
    output = subprocess.check_output([objdump, "--macho", "--rebase", "--bind",
                                      "--lazy-bind", "--weak-bind", artifact], text=True)
    relocations = [(int(line.split()[2], 16), 8) for line in output.splitlines()
                   if line.lstrip().startswith("__")]
    return regions, relocations


def check(objdump, artifact, target, image, digest):
    os_name, isa = target.split("-")
    entry, size, edges = disassemble(objdump, artifact, isa, image)
    root = Path(__file__).resolve().parents[1] / "runner"
    data = artifact.read_bytes()
    if os_name == "macos":
        info = macho(artifact, image, SYMBOL, {"x86_64": 0x01000007, "arm64": 0x0100000c}[isa], objdump)
        require(int(info["address"], 16) == entry, "Mach-O symbol disagrees with the decoder")
        regions, relocations = macho_ranges(data, objdump, artifact)
        label, page = "Mach-O", (16384 if isa == "arm64" else 4096)
    else:
        import hashlib
        with tempfile.TemporaryDirectory(prefix="put16-linked-image-") as scratch:
            symbol = Path(scratch) / "symbol.bin"
            symbol.write_bytes(image[:size])
            symbol_digest = hashlib.sha256(image[:size]).hexdigest()
            if os_name == "linux":
                elf = module(root / "check_put16_arm64_image.py", "leaf_elf")
                elf.check(artifact, symbol, symbol_digest, SYMBOL, size, 0, size,
                          {"x86_64": 62, "arm64": 183, "riscv64": 243}[isa])
                regions, relocations = elf_ranges(data, isa)
                label, page = "ELF", 4096
            else:
                pe = module(root / "check_put16_arm64_pe.py", "leaf_pe")
                pe.check_image(artifact, symbol, symbol_digest, SYMBOL, {"x86_64": 0x8664, "arm64": 0xaa64}[isa])
                regions, relocations = pe_ranges(data)
                label, page = "PE", 4096
    check_ranges(data, regions, relocations, [(entry, image), *((pc, raw) for _, pc, raw in edges)], page)
    return {"entry": hex(entry), "format": label, "image_sha256": digest,
            "calls": [{"caller": caller, "site": hex(pc), "bytes": raw.hex(),
                       "continuation": hex(pc + len(raw))} for caller, pc, raw in edges]}
