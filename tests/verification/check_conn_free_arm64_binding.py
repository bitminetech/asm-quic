#!/usr/bin/env python3
"""Bind the cleanup dispatch proof to independent linked-runner extraction."""

import argparse
import json
import re
import struct
from pathlib import Path

PROFILES = ("linux-arm64", "macos-arm64", "windows-arm64")


def check_binding(audit: dict, proof: str) -> None:
    words = re.search(r"def linkedWords : List \(BitVec 32\) :=\s*\[(.*?)\]", proof, re.S)
    assert words is not None
    segment = b"".join(struct.pack("<I", int(word, 16))
                       for word in re.findall(r"0x[0-9a-f]+", words.group(1)))
    for profile in PROFILES:
        linked = audit[profile]
        entry = linked["entry"]
        image = bytes.fromhex(linked["image"])
        assert image[48:88] == segment, (profile, "instruction image")
        assert [52, 88] in linked["branches"], (profile, "missing-ring continuation")
        assert [72, 80] in linked["branches"], (profile, "empty-history continuation")
        for offset in (76, 84):
            call, = (site for site in linked["nested"] if site["site"] == entry + offset)
            assert call["callee"] == "quic_heap_free", (profile, offset, "callee")
            assert call["target"] == entry + 48 - 34880, (profile, offset, "target")
        print(f"{profile}: ring dispatch image and linked edges match")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path, help="independently extracted linked profiles")
    args = parser.parse_args()
    with args.audit.open() as file:
        audit = json.load(file)
    root = Path(__file__).resolve().parents[2]
    check_binding(audit, (root / "lean/Proofs/QuicConnFreeARM64.lean").read_text())


if __name__ == "__main__":
    main()
