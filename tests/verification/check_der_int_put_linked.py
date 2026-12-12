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
        root / "integration/quic-der-int-put-linked-6e472f9.json",
        "fbbcaa03a78dcbdefa52489b5ecc42cb253fb696c845475d3e3548f3a609474d",
    ))
    manifest = json.loads(sealed(
        trusted / "artifacts-6e472f9/runners.json",
        "51e5ef38597fe80e3b28d4b2b3f61e620caacb7aca2c0c272b2d6d4adb445a3a",
    ))
    runtime_lines = sealed(
        root / "integration/focused-images-1cf7c52/quic_der_int_put.log",
        "8f7df3795e0def5bcabba0e6f949bdf595a43cc203979c099b7f0a7e92beddfc",
    ).decode().splitlines()
    images = trusted / "quic-der-int-put-images-6e472f9"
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
            if call["caller"] != "quic_der_sig_put" or call_target(profile, call["site"], code) != entry:
                raise ValueError(f"{profile} contains an unexpected incoming call")
        if profile == "linux-riscv64":
            if (images / "linux-riscv64-fetch.bin").read_bytes() != image + bytes.fromhex(row["padding"]):
                raise ValueError("RV64 fetch extent differs from the linked body and padding")
        if f"PASS {profile} exact function bytes and 262144 cases" not in runtime_lines:
            raise ValueError(f"{profile} has no sealed focused runtime evidence")
        print(f"PASS {profile} linked artifact, two direct callers, leaf audit and focused runtime evidence")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("registration", type=Path)
    args = parser.parse_args()
    check(args.evidence_root, args.registration)
