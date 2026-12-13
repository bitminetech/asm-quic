#!/usr/bin/env python3
"""Check the sealed linked images and direct call sites against Lean registration."""

import argparse
import hashlib
import json
from pathlib import Path


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def sealed(path, digest):
    data = path.read_bytes()
    if sha256(data) != digest:
        raise ValueError(f"unexpected digest for {path}")
    return data


def signed(value, width):
    sign = 1 << (width - 1)
    return (value ^ sign) - sign


def call_target(profile, site, code):
    word = int.from_bytes(code, "little")
    if profile.endswith("-arm64") and len(code) == 4 and word >> 26 == 0b100101:
        return site + 4 * signed(word & 0x3FFFFFF, 26)
    if profile.endswith("-x86_64") and len(code) == 5 and code[0] == 0xE8:
        return site + 5 + int.from_bytes(code[1:], "little", signed=True)
    if profile == "linux-riscv64" and len(code) == 4 and word & 0xFFF == 0xEF:
        immediate = (
            ((word >> 31) << 20)
            | (((word >> 12) & 0xFF) << 12)
            | (((word >> 20) & 1) << 11)
            | (((word >> 21) & 0x3FF) << 1)
        )
        return site + signed(immediate, 21)
    raise ValueError(f"{profile} has an unexpected instruction at {site:#x}")


def check(root, registration):
    trusted = root / "trusted"
    audit = json.loads(sealed(
        root / "integration/quic-der-int-get-linked-f0cbbfc.json",
        "b59fb42779f11e0cddbae0725d6527375d48597e8a85eb11d0cee3108925840d",
    ))
    manifest = json.loads(sealed(
        trusted / "artifacts-f0cbbfc/runners.json",
        "6e583a1076f65ec057973efea3bee5b29e01d79832afd03ea13a501b18f85c76",
    ))
    runtime_lines = sealed(
        root / "integration/focused-images-f0cbbfc/quic_der_int_get.log",
        "f004a192f5fd1a89dbb6ef2c6e42db8516ad6ee77aff83713da9a3c526e43cbd",
    ).decode().splitlines()
    images = trusted / "quic-der-int-get-images-f0cbbfc"
    for line in registration.read_text().splitlines():
        profile, entry, first, second = line.split()
        entry, first, second = map(int, (entry, first, second))
        row = audit[profile]
        binary = manifest["artifacts"][profile]
        if binary["sha256"] != row["artifact_sha256"]:
            raise ValueError(f"{profile} has inconsistent linked artifact digests")
        sealed(root / binary["path"], binary["sha256"])
        image = sealed(images / f"{profile}.bin", row["image_sha256"])
        if bytes.fromhex(row["image"]) != image or row["entry"] != entry or row["nested"]:
            raise ValueError(f"{profile} diverges from the sealed leaf audit")
        if [call["site"] for call in row["calls"]] != [first, second]:
            raise ValueError(f"{profile} diverges from the registered incoming call sites")
        for call in row["calls"]:
            code = bytes.fromhex(call["bytes"])
            if call["caller"] != "quic_der_sig_get" or call_target(profile, call["site"], code) != entry:
                raise ValueError(f"{profile} contains an unexpected incoming call")
        if f"PASS {profile} exact function bytes and 286770 cases" not in runtime_lines:
            raise ValueError(f"{profile} has no sealed focused runtime evidence")
        print(f"PASS {profile} linked artifact, two direct callers, leaf audit and focused runtime evidence")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("registration", type=Path)
    args = parser.parse_args()
    check(args.evidence_root, args.registration)
