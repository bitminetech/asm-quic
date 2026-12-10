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


def check(artifact, image_file, digest):
    expected = image_file.read_bytes()
    if len(expected) != 28 or hashlib.sha256(expected).hexdigest() != digest:
        raise ValueError("the external 28-byte image does not match the trusted digest")
    data = artifact.read_bytes()

    def unpack(fmt, offset):
        size = struct.calcsize(fmt)
        if offset < 0 or offset + size > len(data):
            raise ValueError("ELF structure extends outside the artifact")
        return struct.unpack_from(fmt, data, offset)

    h = unpack("<16sHHIQQQIHHHHHH", 0)
    if h[0][:7] != b"\x7fELF\x02\x01\x01" or h[1] != 2 or h[2] != 183:
        raise ValueError("expected a linked ELF64 little-endian AArch64 executable")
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
            if names[name:end] == b"quic_put16":
                symbols.append((info, section_index, value, length))
    if len(symbols) != 1:
        raise ValueError("expected exactly one quic_put16 symbol")
    info, index, address, length = symbols[0]
    if info & 15 != 2 or index >= shnum or length != len(expected):
        raise ValueError("helper symbol has the wrong type, section, or size")
    section = sections[index]
    if section[1] != 1 or not section[2] & 4 or address < section[3]:
        raise ValueError("helper is not in executable program data")
    relative = address - section[3]
    if relative + length > section[5]:
        raise ValueError("helper extends beyond its section")
    start = section[4] + relative
    if start + length > len(data) or data[start:start + length] != expected:
        raise ValueError("linked helper bytes differ from the externally pinned image")
    segments = [unpack("<IIQQQQQQ", phoff + i * phsize) for i in range(phnum)]
    if not any(p[0] == 1 and p[1] & 1 and p[3] <= address and
               address + length <= p[3] + p[5] and
               p[2] + address - p[3] == start for p in segments):
        raise ValueError("helper is not covered by an executable file-backed load segment")
    for section in sections:
        if section[1] not in (4, 9):  # SHT_RELA / SHT_REL
            continue
        offset, size, entsize = section[4], section[5], section[9]
        minimum = 24 if section[1] == 4 else 16
        if entsize != minimum or size % entsize:
            raise ValueError("unsupported ELF relocation table")
        for pos in range(offset, offset + size, entsize):
            reloc_address, = unpack("<Q", pos)
            if address <= reloc_address < address + length:
                raise ValueError("relocation affects the helper image")
    print(f"PASS scoped linked image: {artifact} SHA-256 {hashlib.sha256(data).hexdigest()}")
    print("Theorem, caller paths and runtime loader binding require separate checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("trusted_image", type=Path)
    parser.add_argument("trusted_sha256")
    args = parser.parse_args()
    if len(args.trusted_sha256) != 64 or any(c not in "0123456789abcdef" for c in args.trusted_sha256):
        parser.error("trusted_sha256 must be a lowercase SHA-256")
    check(args.artifact, args.trusted_image, args.trusted_sha256)


if __name__ == "__main__":
    main()
