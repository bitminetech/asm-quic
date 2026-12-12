#!/usr/bin/env python3
"""Reuse the TLS append proof at the append-in runners' linked coordinates."""

import argparse
from pathlib import Path
import re


EXPECTED = ("Baseline", "ARM64", "X86_64", "RISCV64")
CANDIDATE = (
    "Baseline", "ARM64", "ARM64Loop", "ARM64Run", "ARM64Equal",
    "X86_64", "X86_64Loop", "X86_64Run", "X86_64Equal",
    "RISCV64Decode", "RISCV64Scalar", "RISCV64Memory", "RISCV64Loop",
    "RISCV64Run", "RISCV64Equal",
)


def specialize(source: str, role: str, suffix: str) -> str:
    source = source.replace("Quic.TlsAppend", "Quic.AppendIn.Leaf")
    source = re.sub(
        r"((?:Expected|Proofs)\.)QuicTlsAppend(?!Reference\b)",
        r"\1QuicAppendInLeaf",
        source,
    )
    if role == "Expected" and suffix == "Baseline":
        source = source.replace(
            "import Expected.QuicTlsAppendReference",
            """import Expected.QuicTlsAppendReference
import Expected.QuicAppendInLinked""",
        )
        source = source.replace(
            "abbrev Word",
            """export Quic.TlsAppend (capacity fits reference StoredAgrees)

abbrev Word""",
            1,
        )
        source = re.sub(
            r"def linkedEntry : Profile → Address.*?(?=def imageLength)",
            """def linkedEntry : Profile → Address := Quic.AppendIn.linkedLeaf

def linkedCalls (p : Profile) : List Address :=
  Quic.AppendIn.otherLeafCall p :: Quic.AppendIn.incomingCalls p

""",
            source,
            flags=re.S,
        )
    if role == "Proofs" and suffix == "Baseline":
        source = source.replace("open Quic.Baseline", "open Quic.Baseline\nopen Quic.TlsAppend (storedAgrees)", 1)
    return source


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("role", choices=("Expected", "Proofs"))
    parser.add_argument("source", type=Path, help="directory containing original Lean modules")
    parser.add_argument("destination", type=Path, help="directory for specialized Lean modules")
    args = parser.parse_args()
    for suffix in EXPECTED if args.role == "Expected" else CANDIDATE:
        original = args.source / args.role / f"QuicTlsAppend{suffix}.lean"
        output = args.destination / args.role / f"QuicAppendInLeaf{suffix}.lean"
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("x", encoding="utf-8") as handle:
            handle.write(specialize(original.read_text(encoding="utf-8"), args.role, suffix))


if __name__ == "__main__":
    main()
