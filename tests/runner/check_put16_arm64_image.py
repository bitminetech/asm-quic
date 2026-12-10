"""Compare the ARM64 helper in a linked Linux ELF with an external image pin.

Run this checker from the independently pinned snapshot. The caller supplies the
snapshot's image file and its trusted SHA-256, not an image from the candidate.
This narrow check does not establish theorem identity, caller paths, loader
binding, or correctness of the ELF extraction code.
"""

import argparse
import hashlib
from pathlib import Path
import struct


def check(artifact, image_file, digest, symbol="quic_put16", image_size=28, image_offset=0, symbol_size=None, machine=183):
    if not symbol.isascii() or not symbol.isidentifier() or image_size <= 0 or image_offset < 0:
        raise ValueError("invalid pinned symbol or byte range")
    if symbol_size is None:
        symbol_size = image_size
    if symbol_size <= 0 or image_offset + image_size > symbol_size:
        raise ValueError("byte range extends beyond the pinned symbol size")
    expected = image_file.read_bytes()
    if len(expected) != image_size or hashlib.sha256(expected).hexdigest() != digest:
        raise ValueError("the external image does not match the pinned length and digest")
    data = artifact.read_bytes()

    def unpack(fmt, offset):
        size = struct.calcsize(fmt)
        if offset < 0 or offset + size > len(data):
            raise ValueError("ELF structure extends outside the artifact")
        return struct.unpack_from(fmt, data, offset)

    h = unpack("<16sHHIQQQIHHHHHH", 0)
    if machine not in (62, 183, 243) or h[0][:7] != b"\x7fELF\x02\x01\x01" or h[1] != 2 or h[2] != machine:
        raise ValueError("unexpected linked ELF64 little-endian executable")
    phoff, shoff, phsize, phnum, shsize, shnum = h[5], h[6], h[9], h[10], h[11], h[12]
    if phsize != 56 or shsize != 64 or not shnum:
        raise ValueError("unsupported ELF header layout")
    sections = [unpack("<IIQQQQIIQQ", shoff + i * shsize) for i in range(shnum)]
    symbols = []
    for section in sections:
        if section[1] != 2:  # SHT_SYMTAB
            continue
        offset, size, strings_index, entsize = section[4], section[5], section[6], section[9]
        if entsize != 24 or size % entsize or strings_index >= shnum:
            raise ValueError("unsupported ELF symbol table")
        strings = sections[strings_index]
        if strings[4] + strings[5] > len(data):
            raise ValueError("invalid ELF string table")
        names = data[strings[4]:strings[4] + strings[5]]
        for pos in range(offset, offset + size, entsize):
            name, info, _, section_index, value, length = unpack("<IBBHQQ", pos)
            if name >= len(names):
                raise ValueError("invalid ELF symbol name")
            end = names.find(b"\0", name)
            if end < 0:
                raise ValueError("unterminated ELF symbol name")
            if names[name:end] == symbol.encode("ascii"):
                symbols.append((info, section_index, value, length))
    if len(symbols) != 1:
        raise ValueError(f"expected exactly one {symbol} symbol")
    info, index, address, length = symbols[0]
    if info & 15 != 2 or index >= shnum or length != symbol_size:
        raise ValueError("helper symbol has the wrong type, section, or size")
    section = sections[index]
    if section[1] != 1 or not section[2] & 4 or address < section[3]:
        raise ValueError("helper is not in executable program data")
    relative = address - section[3]
    if relative + length > section[5]:
        raise ValueError("helper extends beyond its section")
    symbol_start = section[4] + relative
    start = symbol_start + image_offset
    if start + image_size > len(data) or data[start:start + image_size] != expected:
        raise ValueError("linked helper bytes differ from the externally pinned image")
    segments = [unpack("<IIQQQQQQ", phoff + i * phsize) for i in range(phnum)]
    loads = [p for p in segments if p[0] == 1]
    matching = [p for p in loads if p[3] <= address and address + length <= p[3] + p[5]
                and p[2] + address - p[3] == symbol_start]
    if len(matching) != 1 or matching[0][1] & 7 != 5:
        raise ValueError("helper is not in a unique readable executable, nonwritable load segment")
    for p in loads:
        if p[1] & 2 and p[3] < address + length and p[3] + p[6] > address:
            raise ValueError("writable load segment overlaps the helper")
    for section in sections:
        if section[1] == 19:  # SHT_RELR has a different packed format.
            raise ValueError("unsupported packed ELF relocation table")
        if section[1] not in (4, 9):  # SHT_RELA / SHT_REL
            continue
        offset, size, entsize = section[4], section[5], section[9]
        minimum = 24 if section[1] == 4 else 16
        if entsize != minimum or size % entsize:
            raise ValueError("unsupported ELF relocation table")
        for pos in range(offset, offset + size, entsize):
            reloc_address, info = unpack("<QQ", pos)
            kind = info & 0xffffffff
            if kind == 0:
                continue
            # These development executables use only pointer-sized IRELATIVE.
            if kind != {62: 37, 183: 1032, 243: 58}[machine]:
                raise ValueError("unsupported ELF relocation type")
            if reloc_address < address + length and reloc_address + 8 > address:
                raise ValueError("relocation affects the helper image")
    print(f"PASS scoped linked image: {artifact} SHA-256 {hashlib.sha256(data).hexdigest()}")
    print("Theorem, caller paths and runtime loader binding require separate checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("trusted_image", type=Path)
    parser.add_argument("trusted_sha256")
    parser.add_argument("--symbol", default="quic_put16")
    parser.add_argument("--image-size", type=int, default=28)
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--symbol-size", type=int)
    args = parser.parse_args()
    if len(args.trusted_sha256) != 64 or any(c not in "0123456789abcdef" for c in args.trusted_sha256):
        parser.error("trusted_sha256 must be a lowercase SHA-256")
    check(args.artifact, args.trusted_image, args.trusted_sha256, args.symbol,
          args.image_size, args.offset, args.symbol_size)


if __name__ == "__main__":
    main()
