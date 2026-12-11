#!/usr/bin/env python3
"""Independent loss detection and persistent congestion vectors from RFC 9002."""
from dataclasses import dataclass
from pathlib import Path
import argparse

NONE = (1 << 64) - 1
ELICIT, FLIGHT = 2, 4


@dataclass(frozen=True)
class Packet:
    pn: int
    sent: int
    space: int = 2
    flags: int = ELICIT | FLIGHT


@dataclass(frozen=True)
class Case:
    packets: tuple
    now: int
    largest: int = 100
    latest: int = 0
    smooth: int = 0
    space: int = 2
    first: int = NONE
    acks: tuple = ()


def expected(c):
    delay = max(1000, 9 * max(c.latest, c.smooth) // 8)
    considered = [(i, p) for i, p in enumerate(c.packets)
                  if c.space < 3 and c.largest != NONE and p.space == c.space
                  and p.pn <= c.largest]
    lost = [(i, p) for i, p in considered
            if p.sent + delay <= c.now or p.pn + 3 <= c.largest]
    pending = [p.sent + delay for i, p in considered if (i, p) not in lost]
    latest = max((p.sent for _, p in lost if p.flags & FLIGHT), default=0)
    endpoints = [p.sent for _, p in lost if p.flags & ELICIT and p.sent > c.first]
    span = max((hi - lo for lo in endpoints for hi in endpoints if lo <= hi
                and not any(lo < ack.sent < hi for ack in c.acks)), default=0)
    return sum(1 << i for i, _ in lost), min(pending) if pending else None, latest, span


def cases():
    endpoints = (Packet(80, 100), Packet(81, 3100), Packet(82, 6700))
    return [
        Case((), 0),
        Case((Packet(0, 0),), 50_000, largest=NONE),
        Case((Packet(0, 0),), 50_000, largest=4, space=3),
        Case((Packet(99, 0),), 999),
        Case((Packet(99, 0),), 1000),
        Case((Packet(99, 1000),), 999),
        Case((Packet(97, 1000),), 999),
        Case((Packet(98, 1000),), 999),
        Case((Packet(100, 10), Packet(101, 11), Packet(0, 12, 0)), 1010),
        Case((Packet(98, 1000), Packet(99, 1100, flags=0)), 1000),
        Case((Packet(100, 0),), 1124, latest=1000, smooth=999),
        Case((Packet(100, 0),), 1125, latest=999, smooth=1000),
        Case((Packet(100, 0),), 1126, latest=1001),
        Case((Packet(100, 0),), (1 << 62) + 10, latest=1 << 62),
        Case((Packet(100, 0),), NONE - 1, latest=NONE),
        Case((Packet(100, NONE - 1001),), NONE - 1002),
        Case((Packet(100, NONE - 1000),), NONE - 1001),
        Case((Packet(100, NONE - 999),), NONE - 1000),
        Case((Packet(98, 1000), Packet(99, 1001)), 2000),
        Case(endpoints, 7000, first=10),
        Case(endpoints, 7000, first=10, acks=(Packet(7, 3100, 0, 0),)),
        Case(endpoints, 7000, first=10, acks=(Packet(7, 1500, 1, 0), Packet(8, 4000, 0, 0))),
        Case(endpoints, 7000, first=10, acks=(Packet(7, 100, 1, 0), Packet(8, 6700, 0, 0))),
        Case(endpoints, 7000, first=3100),
        Case(endpoints[:2], 7000, first=10),
        Case(endpoints, 7000),
        Case((Packet(80, 100), Packet(81, 3100, flags=0), Packet(82, 6700)), 7000, first=10),
    ]


def c_packet(p):
    return f"{{{p.pn}ULL, {p.sent}ULL, {p.space}ULL, {p.flags}ULL}}"


def c_vector(c):
    lost, timer, latest, span = expected(c)
    timer = min(timer, NONE) if timer is not None else NONE
    fields = (c.now, c.largest, c.latest, c.smooth, c.space, c.first, len(c.packets),
              len(c.acks), lost, timer, latest, span)
    scalars = ", ".join(f"{x}ULL" for x in fields)
    packets = ", ".join(map(c_packet, c.packets)) or "{0}"
    acks = ", ".join(map(c_packet, c.acks)) or "{0}"
    return f"    {{{scalars}, {{{packets}}}, {{{acks}}}}},"


def lean_packet(p):
    flight = str(bool(p.flags & FLIGHT)).lower()
    elicit = str(bool(p.flags & ELICIT)).lower()
    return f"⟨{p.space}, {p.pn}, {p.sent}, {flight}, {elicit}⟩"


def lean_option(n):
    return "none" if n is None else f"(some {n})"


def lean_vector(c):
    if c.space >= 3:
        return ""
    lost_mask, timer, latest, span = expected(c)
    packets = ", ".join(map(lean_packet, c.packets))
    lost = ", ".join(lean_packet(p) for i, p in enumerate(c.packets) if lost_mask & (1 << i))
    acks = ", ".join(f"⟨{p.space}, {p.pn}, {p.sent}, true⟩" for p in c.acks)
    largest = lean_option(None if c.largest == NONE else c.largest)
    first = lean_option(None if c.first == NONE else c.first)
    return (
        f"#guard (let result := detectAndRemove {c.space} {c.now} {c.latest} {c.smooth}"
        f" {largest} [{packets}];\n"
        f"  result == ⟨[{lost}], {lean_option(timer)}⟩ && latestInFlightLoss result.lost == {latest} &&\n"
        f"  persistentCongestionSpan {first} [{acks}] result.lost == {span})\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("c_output", type=Path)
    parser.add_argument("lean_output", type=Path)
    args = parser.parse_args()
    vectors = cases()
    c_lines = "\n".join(map(c_vector, vectors))
    lean_lines = "\n".join(map(lean_vector, vectors))
    args.c_output.write_text(f"static const struct vector vectors[] = {{\n{c_lines}\n}};\n")
    args.lean_output.write_text(f"import Reference.QuicDetectLoss\nopen Quic.DetectLoss\n\n{lean_lines}")


if __name__ == "__main__":
    main()
