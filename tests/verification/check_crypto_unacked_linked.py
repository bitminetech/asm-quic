#!/usr/bin/env python3
"""Compare sealed Lean call sites to the seven-profile linked audit."""

import hashlib
import json
import sys
from pathlib import Path


def signed(value, bits):
    return value - (1 << bits) if value & (1 << (bits - 1)) else value


def target(profile, pc, code):
    word = int.from_bytes(code, "little")
    if profile.endswith("-arm64"):
        assert word >> 26 == 0b100101
        return pc + 4 * signed(word & 0x03FFFFFF, 26)
    if profile.endswith("-x86_64"):
        assert code[0] == 0xE8
        return pc + 5 + int.from_bytes(code[1:], "little", signed=True)
    assert word & 0xFFF == 0x0EF
    delta = (
        ((word >> 31) << 20)
        | (((word >> 12) & 0xFF) << 12)
        | (((word >> 20) & 1) << 11)
        | (((word >> 21) & 0x3FF) << 1)
    )
    return pc + signed(delta, 21)


def main(audit_path, sites_path):
    source = Path(audit_path).read_bytes()
    assert hashlib.sha256(source).hexdigest() == (
        "36c6d7dbeb1deea46b9db0d8f570d5d867ed646624ace2aba00ca4f27c8e33f4"
    )
    audit = json.loads(source)
    checks = set()
    for line in Path(sites_path).read_text().splitlines():
        profile, *fields = line.split()
        entry, site, length, *encoded = map(int, fields)
        call, continuation = bytes(encoded[:length]), bytes(encoded[length:])
        recorded = audit[profile]
        assert recorded["entry"] == entry
        assert recorded["nested"] == []
        assert len(recorded["calls"]) == 1
        caller = recorded["calls"][0]
        assert caller["caller"] == "quic_on_loss_timer"
        assert caller["site"] == site
        assert bytes.fromhex(caller["bytes"]) == call
        assert bytes.fromhex(caller["continuation"]) == continuation
        assert target(profile, site, call) == entry
        assert profile not in checks
        checks.add(profile)
        print(f"PASS exact linked caller and continuation {profile}")
    assert checks == set(audit)


if __name__ == "__main__":
    main(*sys.argv[1:])
