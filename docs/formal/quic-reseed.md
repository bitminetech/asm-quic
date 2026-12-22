# Reseeding the node generator

[`quic_reseed`](../reference/node.md#function-quic_reseed) replaces the
32 bytes at node offset 224 with the [reference digest](../../lean/Reference/QuicReseed.lean).
It stages the old key followed by the entropy in an 88-byte ByteList with
header words 88, 24 and 64. The [packing proof](../../lean/Proofs/QuicReseedMemory.lean)
connects the eleven little-endian stores to the exact 64-byte input.
The enclosing proof derives the entry conditions for the imported
[SHA-256 implementation](../models/sha256-dependency.md) and uses its
execution and return proofs. Only the key and private stack can change in RAM.

| Expected statement | Proof | Wrapper bytes | Steps before and after SHA | Stack below entry SP |
|---|---|---:|---:|---:|
| [x86-64](../../lean/Expected/QuicReseedX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicReseedX86_64Registered.lean) | 162 | 29 + 8 | 696 |
| [ARM64](../../lean/Expected/QuicReseedARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicReseedARM64Registered.lean) | 132 | 25 + 8 | 608 |
| [RV64](../../lean/Expected/QuicReseedRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicReseedRISCV64Registered.lean) | 132 | 39 + 15 | 688 |

The [registered requirements](../../lean/Expected/QuicReseedRegistered.lean)
bound the complete call at 10,500 instructions. The x86-64 caller supplies
an additional eight-byte return word. The RV64 last fetch at offset 130
uses two bytes. The two runs fix the profile, placement, stack, return,
node and entropy addresses. Their instruction and data access observations
agree even when both secrets change. Costs computed from those observations
agree. The claim excludes physical timing, speculation, entropy quality,
secure erasure and caller scheduling. Stack and volatile registers may
retain secret data.

The caller and loader provide ordinary RAM, instruction support, initial
registers, mapping and permission grants as specified in the
[x86-64](../../lean/Expected/QuicReseedX86Entry.lean),
[ARM64](../../lean/Expected/QuicReseedARM64Entry.lean) and
[RV64](../../lean/Expected/QuicReseedRISCV64Entry.lean) entry conditions.
The non-vacuity witnesses cover distinct secret inputs at identical addresses
and simultaneous placement of the data, stack and linked images. They leave
the full OS machine and permissions to the environment.

The [binding check](../../tests/verification/check_reseed_linked.py) checks
the incoming call from `quic_step`, the wrapper and call window, and the
full scalar SHA image including its constants. The loader must preserve
these bytes and direct edges under a common slide. The test harness runs
[Lean vectors](../../tests/verification/QuicReseedReferenceVectors.lean)
for 24 keys crossed with 24 entropy strings at two placements. It compares
the complete 512-byte arena, including the unchanged counter and entropy.
The seven linked text tests use Linux execution, with QEMU for ARM64 and
RV64. Extracted macOS and Windows text tests cover the core ABI only.
