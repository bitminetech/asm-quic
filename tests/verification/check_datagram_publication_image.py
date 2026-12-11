#!/usr/bin/env python3
"""Bind the ARM64 publication proof to independently extracted linked images."""

import argparse
import json
import re
import struct
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("linked_image_manifest", type=Path)
args = parser.parse_args()
manifest = json.loads(args.linked_image_manifest.read_text())
root = Path(__file__).resolve().parents[2]
model = (root / "lean/Models/QuicDatagramARM64Publication.lean").read_text()


def encoded(name):
    declaration = rf"def {name} : List \(BitVec 32\) := \[([^\]]+)\]"
    words = re.search(declaration, model)[1]
    return b"".join(struct.pack("<I", int(word, 16)) for word in words.split(","))


expected = encoded("classificationWords") + encoded("words")
start = 0x240
for profile in ("linux-arm64", "macos-arm64", "windows-arm64"):
    image = bytes.fromhex(manifest[profile]["image"])
    if image[start:start + len(expected)] != expected:
        raise SystemExit(f"{profile} quic_datagram classification and publication bytes differ from the Lean model")
    print(f"{profile} classification and publication bytes match")
