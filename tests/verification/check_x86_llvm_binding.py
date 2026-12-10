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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("object", "image", "mapping", "objdump", "nm"):
        parser.add_argument(f"--{name}", required=True)
        parser.add_argument(f"--{name}-sha256", required=True)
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
    all_bytes = bytearray()
    for (actual_offset, raw, asm), entry in zip(decoded, expected, strict=True):
        if not entry.get("model"):
            raise ValueError("missing reviewed Lean constructor mapping")
        if (actual_offset != offset or actual_offset != entry["offset"] or
                raw != bytes.fromhex(entry["bytes"]) or asm != entry["asm"]):
            raise ValueError(f"instruction mismatch at {offset}: {(actual_offset, raw.hex(), asm)} vs {entry}")
        all_bytes.extend(raw)
        offset += len(raw)
    if offset != size or bytes(all_bytes) != image:
        raise ValueError("symbol bytes differ from the frozen image")
    print(f"PASS {symbol}: {size} bytes, {len(decoded)} LLVM-decoded instructions")
    print("Lean constructor correspondence is a separately reviewed mapping assumption.")


if __name__ == "__main__":
    main()
