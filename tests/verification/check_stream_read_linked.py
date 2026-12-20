#!/usr/bin/env python3
"""Check that independently replayed Lean image and site data match the linked audit."""

import hashlib
import json
import pathlib
import sys


def signed(n, bits):
    sign = 1 << (bits - 1)
    return (n ^ sign) - sign


def direct_target(architecture, site, encoding):
    word = int.from_bytes(encoding, "little")
    if architecture == "x86_64":
        assert len(encoding) == 5 and encoding[0] == 0xE8
        return site + 5 + int.from_bytes(encoding[1:], "little", signed=True)
    if architecture == "arm64":
        assert len(encoding) == 4 and word >> 26 == 0b100101
        return site + 4 * signed(word & 0x03ffffff, 26)
    assert architecture == "riscv64"
    assert len(encoding) == 4 and word & 0xfff == 0x0ef
    imm = ((word >> 31) << 20) | (((word >> 12) & 0xff) << 12)
    imm |= (((word >> 20) & 1) << 11) | (((word >> 21) & 0x3ff) << 1)
    return site + signed(imm, 21)


def main():
    audit_path, sites_path = map(pathlib.Path, sys.argv[1:])
    audit = json.loads(audit_path.read_text())
    sites = {}
    for line in sites_path.read_text().splitlines():
        target, entry, call, width = line.split()
        assert target not in sites, target
        sites[target] = (int(entry), int(call), int(width))
    assert audit.keys() == sites.keys()

    for target, (entry, call, width) in sites.items():
        record = audit[target]
        assert record["entry"] == entry, target
        assert not record["nested"], target
        calls = record["calls"]
        assert len(calls) == 1, target
        edge = calls[0]
        assert edge["caller"] == "quic_stream_frame", target
        assert edge["site"] == call, target
        assert len(bytes.fromhex(edge["bytes"])) == width, target
        architecture = target.split("-", 1)[1]
        assert direct_target(architecture, call, bytes.fromhex(edge["bytes"])) == entry, target
        status_check = {"x86_64": "4885c0", "arm64": "a00500b5", "riscv64": "51ed"}
        assert edge["continuation"] == status_check[architecture], target
        actual = pathlib.Path(f"stream-read-{architecture}.bin").read_bytes()
        assert hashlib.sha256(actual).hexdigest() == record["image_sha256"], target
        print(f"PASS {target} linked entry, body, return site and leaf call scope")


if __name__ == "__main__":
    main()
