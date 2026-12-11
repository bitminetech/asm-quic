#!/usr/bin/env python3
"""Generate integer transport parameter vectors from RFC 9000 §16 and §18."""

from itertools import product


BOUNDARIES = (0, 1, 63, 64, 65, 16383, 16384, 16385, 2**30 - 1, 2**30,
              2**30 + 1, 2**62 - 1)


def varint(value):
    for selector, width in enumerate((1, 2, 4, 8)):
        if value < 1 << (8 * width - 2):
            return (value | selector << (8 * width - 2)).to_bytes(width, "big")
    raise ValueError("value does not fit a QUIC varint")


if __name__ == "__main__":
    for ident, value in product(BOUNDARIES, repeat=2):
        payload = varint(value)
        wire = varint(ident) + varint(len(payload)) + payload
        octets = ", ".join(f"0x{byte:02x}" for byte in wire)
        print(f"    {{{ident}ULL, {value}ULL, {len(wire)}, {{{octets}}}}},")
