#!/usr/bin/env python3
"""Check a pinned ELF symbol against a separately reviewed LLVM/model mapping.

This checks bytes, boundaries and LLVM's disassembly, not the mathematical
correctness of the reviewed mapping from LLVM text to Lean constructors. Run
with independently pinned inputs and tool binaries in a controlled environment.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess


def pinned(path, expected):
    data = Path(path).read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    if actual != expected.lower():
        raise ValueError(f"digest mismatch for {path}: {actual}")
    return data


def output(*args):
    return subprocess.run(args, check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True).stdout


def linked_placement(data, base, image):
    """Check this fixed, static ELF's file-to-virtual mapping and relocations."""
    if len(data) < 64 or data[:7] != b"\x7fELF\x02\x01\x01":
        raise ValueError("expected little-endian ELF64")
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    _, kind, machine, version, _, phoff, shoff, _, ehsize, phentsize, phnum, shentsize, shnum, _ = hdr
    if (kind, machine, version, ehsize, phentsize, shentsize) != (2, 62, 1, 64, 56, 64):
        raise ValueError("expected fixed-address x86-64 ET_EXEC with standard headers")
    if not phnum or not shnum or phoff + phnum * phentsize > len(data) or shoff + shnum * shentsize > len(data):
        raise ValueError("invalid or extended ELF header tables")
    segments = [struct.unpack_from("<IIQQQQQQ", data, phoff + i * phentsize) for i in range(phnum)]
    if any(seg[0] in (2, 3) for seg in segments):
        raise ValueError("dynamic segment or interpreter requires an unmodeled loader")
    loads = [seg for seg in segments if seg[0] == 1]
    end = base + len(image)
    mappings = [seg for seg in loads if seg[3] <= base and end <= seg[3] + seg[5]]
    if len(mappings) != 1:
        raise ValueError("symbol is not wholly backed by exactly one load segment")
    _, flags, fileoff, vaddr, _, filesz, memsz, _ = mappings[0]
    if flags & 7 != 5 or filesz > memsz or fileoff + filesz > len(data):
        raise ValueError("symbol segment must be readable and executable, not writable")
    start = fileoff + base - vaddr
    if data[start:start + len(image)] != image:
        raise ValueError("load segment does not map the frozen bytes at the symbol address")
    # Linux x86-64 uses 4 KiB pages; no writable segment may share these pages.
    page_start, page_end = base & ~4095, (end + 4095) & ~4095
    for seg in loads:
        _, flags, _, addr, _, _, memsize, _ = seg
        if flags & 2 and (addr & ~4095) < page_end and ((addr + memsize + 4095) & ~4095) > page_start:
            raise ValueError("a writable load segment shares a symbol page")
    relocations = 0
    for i in range(shnum):
        section = struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize)
        _, stype, _, _, offset, length, _, _, _, entsize = section
        if stype == 19:
            raise ValueError("packed RELR relocation section is unsupported")
        if stype not in (4, 9):
            continue
        record = 24 if stype == 4 else 16
        if entsize != record or length % record or offset + length > len(data):
            raise ValueError("invalid relocation section")
        for pos in range(offset, offset + length, record):
            target, info = struct.unpack_from("<QQ", data, pos)
            rtype = info & 0xffffffff
            if rtype == 0:
                continue
            if rtype != 37:  # R_X86_64_IRELATIVE: an eight-byte write
                raise ValueError(f"unsupported relocation type {rtype}")
            if target < end and target + 8 > base:
                raise ValueError("relocation overlaps the proved symbol")
            relocations += 1
    return start, relocations


def linked_asm(entry, symbol, base, starts):
    """Resolve a reviewed in-leaf short JB against this symbol's linked VA."""
    asm = entry["asm"]
    if "{target}" not in asm:
        return asm
    raw = bytes.fromhex(entry["bytes"])
    if len(raw) != 2 or raw[0] != 0x72:
        raise ValueError("expected short JB encoding")
    dest = entry["offset"] + 2 + int.from_bytes(raw[1:], "little", signed=True)
    if dest not in starts or asm != f"jb {{target}} <{symbol}+{dest:#x}>":
        raise ValueError("branch destination disagrees with reviewed instruction boundaries")
    return asm.format(target=hex(base + dest))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("object", "image", "mapping", "objdump", "nm"):
        parser.add_argument(f"--{name}", required=True)
        parser.add_argument(f"--{name}-sha256", required=True)
    parser.add_argument("--linked", action="store_true", help="also check a static ELF executable's load segment and relocations")
    args = parser.parse_args()
    for name in ("object", "image", "mapping", "objdump", "nm"):
        pinned(getattr(args, name), getattr(args, name + "_sha256"))
    image = Path(args.image).read_bytes()
    mapping = json.loads(Path(args.mapping).read_text())
    symbol = mapping["symbol"]
    matches = []
    for line in output(args.nm, "-S", "--defined-only", args.object).splitlines():
        fields = line.split()
        if len(fields) == 4 and fields[3] == symbol:
            matches.append((int(fields[0], 16), int(fields[1], 16), fields[2]))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one sized symbol {symbol}, got {matches}")
    base, size, kind = matches[0]
    if kind not in ("t", "T") or size != len(image):
        raise ValueError(f"unexpected text symbol type/size: {kind}, {size}")
    text = output(args.objdump, "-d", "-M", "intel", f"--disassemble-symbols={symbol}", args.object)
    if f"file format {mapping['format']}" not in text:
        raise ValueError("unexpected object format")
    line_re = re.compile(r"^\s*([0-9a-fA-F]+):\s*((?:[0-9a-fA-F]{2}\s+)+)(.*?)\s*$")
    decoded = []
    for line in text.splitlines():
        match = line_re.match(line)
        if not match:
            continue
        address = int(match.group(1), 16)
        if base <= address < base + size:
            raw = bytes.fromhex(match.group(2))
            decoded.append((address - base, raw, " ".join(match.group(3).lower().split())))
    expected = mapping["instructions"]
    if len(decoded) != len(expected):
        raise ValueError(f"instruction count mismatch: {len(decoded)} != {len(expected)}")
    offset = 0
    starts = {entry["offset"] for entry in expected}
    all_bytes = bytearray()
    for (actual_offset, raw, asm), entry in zip(decoded, expected, strict=True):
        if not entry.get("model"):
            raise ValueError("missing reviewed Lean constructor mapping")
        if (actual_offset != offset or actual_offset != entry["offset"] or
                raw != bytes.fromhex(entry["bytes"]) or asm != linked_asm(entry, symbol, base, starts)):
            raise ValueError(f"instruction mismatch at {offset}: {(actual_offset, raw.hex(), asm)} vs {entry}")
        all_bytes.extend(raw)
        offset += len(raw)
    if offset != size or bytes(all_bytes) != image:
        raise ValueError("symbol bytes differ from the frozen image")
    if args.linked:
        file_offset, relocations = linked_placement(Path(args.object).read_bytes(), base, image)
        print(f"PASS static ELF: RX symbol VA 0x{base:x}, file offset 0x{file_offset:x}, {relocations} nonoverlapping IRELATIVE relocations")
    print(f"PASS {symbol}: {size} bytes, {len(decoded)} LLVM-decoded instructions")
    print("Lean constructor correspondence is a separately reviewed mapping assumption.")


if __name__ == "__main__":
    main()
