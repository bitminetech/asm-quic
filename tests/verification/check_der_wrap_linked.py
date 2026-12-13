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
        root / "integration/quic-der-wrap-linked-36c6742.json",
        "fe9fd8a6ce304b338ec567d166d5a547d54f4e8c7f4b1a6bce0c0d24591d20e6",
    ))
    manifest = json.loads(sealed(
        trusted / "artifacts-36c6742/runners.json",
        "5f570ff4d1056441a3c5b59ebeb38098f0d5e27089e31618e3ed14843b743526",
    ))
    runtime_lines = sealed(
        root / "integration/focused-images-36c6742/quic_der_wrap.log",
        "ec0ddf8127f2186a0a50437b1654338a2b3106d95323523d448210f960a48e29",
    ).decode().splitlines()
    images = trusted / "quic-der-wrap-images-36c6742"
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
        if len(sites) != 11 or len(set(sites)) != 11:
            raise ValueError(f"{profile} must register eleven distinct call sites")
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
        for call in row["calls"]:
            code = bytes.fromhex(call["bytes"])
            if call["caller"] != "quic_cert_build" or call_target(profile, call["site"], code) != entry:
                raise ValueError(f"{profile} contains an unexpected incoming call")
        if profile == "linux-riscv64":
            if (images / "linux-riscv64-fetch.bin").read_bytes() != image + bytes.fromhex(row["padding"]):
                raise ValueError("RV64 fetch extent differs from the linked body and padding")
        if f"PASS {profile} exact function bytes and 15416 cases" not in runtime_lines:
            raise ValueError(f"{profile} has no sealed focused runtime evidence")
        print(f"PASS {profile} linked artifact, eleven direct call sites, leaf audit and focused runtime evidence")
    if seen != profiles:
        raise ValueError(f"missing registrations for {sorted(profiles - seen)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence_root", type=Path)
    parser.add_argument("registration", type=Path)
    args = parser.parse_args()
    check(args.evidence_root, args.registration)
