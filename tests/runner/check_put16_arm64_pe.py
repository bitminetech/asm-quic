#!/usr/bin/env python3
"""Check a linked Windows ARM64 put16 image against externally pinned bytes.

This establishes static PE binding only. Windows loader, memory permissions and
instruction-cache behavior remain target assumptions of the semantic proof.
"""
import argparse
import hashlib
import struct
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('expected_image', type=Path)
    parser.add_argument('--expected-sha256', required=True)
    parser.add_argument('--symbol', default='quic_put16')
    args = parser.parse_args()
    check_image(args.artifact, args.expected_image, args.expected_sha256, args.symbol, 0xaa64)


def check_image(artifact, expected_image, expected_sha256, symbol, expected_machine):
    check(expected_machine in (0xaa64, 0x8664), 'unsupported PE machine')
    data = artifact.read_bytes()
    image = expected_image.read_bytes()
    check(len(image) > 0 and (expected_machine != 0xaa64 or len(image) % 4 == 0),
          'invalid instruction image length')
    check(hashlib.sha256(image).hexdigest() == expected_sha256.lower(), 'expected image digest mismatch')

    def unpack(fmt, offset):
        size = struct.calcsize(fmt)
        check(offset >= 0 and offset + size <= len(data), 'truncated PE structure')
        return struct.unpack_from(fmt, data, offset)

    check(data[:2] == b'MZ', 'missing DOS header')
    pe = unpack('<I', 0x3c)[0]
    check(data[pe:pe + 4] == b'PE\0\0', 'missing PE signature')
    machine, count, _, symptr, nsyms, optsize, flags = unpack('<HHIIIHH', pe + 4)
    check(machine == expected_machine and count and flags & 2, 'unexpected PE executable machine')
    opt = pe + 24
    check(optsize >= 112 + 6 * 8 and unpack('<H', opt)[0] == 0x20b, 'invalid PE32+ optional header')
    check(unpack('<I', opt + 108)[0] >= 6, 'missing relocation data directory')
    reloc_rva, reloc_size = unpack('<II', opt + 112 + 5 * 8)
    sections = []
    for i in range(count):
        fields = unpack('<8sIIIIIIHHI', opt + optsize + i * 40)
        name, vsize, rva, rawsize, rawptr, _, _, nreloc, _, attrs = fields
        check(rawptr + rawsize <= len(data), 'section exceeds file')
        sections.append((name.rstrip(b'\0'), vsize, rva, rawsize, rawptr, nreloc, attrs))

    check(symptr and nsyms and symptr + 18 * nsyms + 4 <= len(data), 'missing COFF symbols')
    string_base = symptr + 18 * nsyms
    string_size = unpack('<I', string_base)[0]
    check(string_size >= 4 and string_base + string_size <= len(data), 'invalid COFF string table')
    matches = []
    i = 0
    while i < nsyms:
        name, value, section, typ, storage, aux = unpack('<8sIhHBB', symptr + 18 * i)
        check(i + aux < nsyms, 'invalid auxiliary symbol count')
        if name[:4] == b'\0\0\0\0':
            offset = struct.unpack('<I', name[4:])[0]
            check(4 <= offset < string_size, 'invalid symbol name offset')
            end = data.find(b'\0', string_base + offset, string_base + string_size)
            check(end >= 0, 'unterminated symbol name')
            name = data[string_base + offset:end]
        else:
            name = name.rstrip(b'\0')
        if name == symbol.encode('ascii'):
            matches.append((value, section, typ, storage))
        i += 1 + aux
    check(len(matches) == 1, 'expected one matching function symbol')
    value, section, typ, storage = matches[0]
    check(0 < section <= count and typ == 0x20 and storage in (2, 3), 'invalid function symbol')
    _, vsize, rva, rawsize, rawptr, nreloc, attrs = sections[section - 1]
    check(attrs & 0x20000000 and attrs & 0x40000000 and not attrs & 0x80000000, 'helper section must be readable executable and nonwritable')
    check(nreloc == 0, 'unexpected COFF section relocations')
    check(value + len(image) <= min(vsize, rawsize), 'helper outside file-backed virtual section')
    start, end = rva + value, rva + value + len(image)
    check(data[rawptr + value:rawptr + value + len(image)] == image, 'linked helper image differs')
    # Windows target assumes 4 KiB page granularity. Reject writable mappings
    # sharing any page with the helper, even when the section ranges differ.
    for j, (_, size, srva, raw, _, _, attr) in enumerate(sections):
        if j != section - 1 and attr & 0x80000000 and max(size, raw):
            lo, hi = srva & ~4095, (srva + max(size, raw) + 4095) & ~4095
            check(hi <= (start & ~4095) or lo >= ((end + 4095) & ~4095), 'writable section shares helper page')

    def map_rva(addr, length):
        found = [(p + addr - va) for _, size, va, raw, p, _, _ in sections
                 if va <= addr and addr + length <= va + min(size, raw)]
        check(len(found) == 1, 'directory not uniquely file-backed')
        return found[0]

    check(bool(reloc_rva) == bool(reloc_size), 'invalid base relocation directory')
    if reloc_size:
        pos = map_rva(reloc_rva, reloc_size)
        limit = pos + reloc_size
        while pos < limit:
            page, size = unpack('<II', pos)
            check(size >= 8 and size % 2 == 0 and pos + size <= limit, 'invalid base relocation block')
            for at in range(pos + 8, pos + size, 2):
                entry = unpack('<H', at)[0]
                kind, address = entry >> 12, page + (entry & 0xfff)
                check(kind in (0, 10), 'unsupported base relocation type')
                if kind == 10:
                    check(address + 8 <= start or address >= end, 'base relocation overlaps helper')
            pos += size
    print('PE helper matches pinned image; RVA %#x, artifact SHA-256 %s' %
          (start, hashlib.sha256(data).hexdigest()))


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, struct.error) as exc:
        raise SystemExit('PE binding failed: ' + str(exc))
