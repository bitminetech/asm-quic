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
        root / "integration/quic-cert-message-linked-f855a0d.json",
        "dd84cdd966afe863c01f7aa2304e6c24941449c9aa2ede31e048db23fa64209e",
    ))
    manifest = json.loads(sealed(
        trusted / "artifacts-f855a0d/runners.json",
        "75ed37e9cbac82d4a984db7ecd3682e5079dad409760df9f9ba82b14f003b5ee",
    ))
    runtime_lines = sealed(
        root / "integration/focused-images-f855a0d/quic_cert_message.log",
        "75f379a9a4f002dc5a7f9840a5261745475bd31684110a9d487b4c293f5f5c4e",
    ).decode().splitlines()
    images = trusted / "quic-cert-message-images-f855a0d"
    profiles = {
        "linux-arm64", "macos-arm64", "windows-arm64",
        "linux-x86_64", "macos-x86_64", "windows-x86_64", "linux-riscv64",
    }
    seen = set()
    for line in registration.read_text().splitlines():
        profile, entry, *sites = line.split()
        if profile not in profiles or profile in seen:
            raise ValueError(f"unexpected or duplicate registration for {profile}")
        seen.add(profile)
        entry = int(entry)
        sites = list(map(int, sites))
        if len(sites) != 2 or len(set(sites)) != 2:
            raise ValueError(f"{profile} must register two distinct call sites")
        row = audit[profile]
        binary = manifest["artifacts"][profile]
        if binary["sha256"] != row["artifact_sha256"]:
            raise ValueError(f"{profile} has inconsistent linked artifact digests")
        sealed(root / binary["path"], binary["sha256"])
        image = sealed(images / f"{profile}.bin", row["image_sha256"])
        if bytes.fromhex(row["image"]) != image or row["entry"] != entry or row["nested"]:
            raise ValueError(f"{profile} diverges from the sealed leaf audit")
        if [call["site"] for call in row["calls"]] != sites:
            raise ValueError(f"{profile} diverges from the registered incoming call sites")
        if {call["caller"] for call in row["calls"]} != {"quic_client_finish", "quic_server_flight"}:
            raise ValueError(f"{profile} has unexpected immediate callers")
        for call in row["calls"]:
            code = bytes.fromhex(call["bytes"])
            if call_target(profile, call["site"], code) != entry:
                raise ValueError(f"{profile} contains an unexpected incoming call")
        isa = profile.split("-", 1)[1]
        if image != (registration.parent / f"{isa}.bin").read_bytes():
            raise ValueError(f"{profile} disagrees with the registered Lean image")
        for source, destination in row["branches"]:
            if source not in row["offsets"] or destination not in row["offsets"]:
                raise ValueError(f"{profile} contains a branch out of the modeled body")
        if profile == "linux-riscv64" and row["padding"]:
            raise ValueError("RV64 requires full, word-aligned instructions without padding")
        if f"PASS {profile} exact function bytes and 16392 cases" not in runtime_lines:
            raise ValueError(f"{profile} has no sealed focused runtime evidence")
        print(f"PASS {profile} linked artifact, two direct call sites, leaf audit and focused runtime evidence")
    if seen != profiles:
        raise ValueError(f"missing registrations for {sorted(profiles - seen)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("registration", type=Path)
    args = parser.parse_args()
    check(args.evidence_root, args.registration)
