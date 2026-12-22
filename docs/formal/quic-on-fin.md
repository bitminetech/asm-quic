# Peer Finished verification

[`quic_on_fin`](../reference/tls.md#function-quic_on_fin) processes the peer's
Finished body before the TLS dispatcher appends it to the transcript.
The [reference](../../lean/Reference/QuicOnFin.lean) returns 306 for a length
other than 32, zero for an exact match and 307 for a mismatch.

## Execution and memory

The length check uses the public pointer difference. For a 32-byte body,
the function saves the original digest in nonvolatile registers and calls
[`quic_finished_mac`](quic-finished-mac.md) with a private stack destination.
It [restores all 32 bytes](../../lean/Proofs/QuicOnFinRestore.lean) at TLS
offset 616 before copying the peer's bytes. This order preserves the
initial input even if the wire span overlaps the digest. The comparison
uses `quic_equal` on the two stack buffers. The wrapper converts the
equality bit to a status by subtracting one and masking with 307. It
overwrites the two buffers with zeros and returns through the common
epilogue. Every path preserves memory outside the private stack.

| Proof | Symbol bytes | Malformed path | 32-byte path excluding MAC | Stack with callees |
| --- | ---: | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicOnFinX86_64Registered.lean) | 217 | 21 | 561 | 2,000 bytes |
| [ARM64](../../lean/Proofs/QuicOnFinARM64Registered.lean) | 212 | 21 | 411 | 1,968 bytes |
| [RISC-V](../../lean/Proofs/QuicOnFinRISCV64Registered.lean) | 190 | 34 | 557 | 2,112 bytes |

Path counts include the equality call where taken. RISC-V also binds the
two padding bytes fetched at the final compressed return.
The [registered requirements](../../lean/Expected/QuicOnFinRegistered.lean)
include the MAC budget for the initial transcript length.

## Conditions and observations

The caller supplies initialized ABI registers, valid return and code
addresses, an aligned private stack, a readable 32-byte secret and an
ordered, readable input span. The TLS block extends through offset 8,167.
It contains an aligned digest and a transcript count of at most 7,440
at offset 720 followed by the transcript at offset 728. The platform
provides the linked code and literal, instruction features, permissions
and RAM mapping required by both nested calls. RISC-V requires unique
physical addresses for writes and ordinary RAM grants for the fetched
instructions and data.

The two runs share code placement, stack, TLS, wire, end, secret and
return addresses and transcript length. RISC-V also shares its mapping.
They have a common instruction and memory-access trace, including the
nested calls, even when the MACs, peer bytes and returned statuses
differ. Any cost derived from that trace agrees. The model excludes
hardware speculation and elapsed time.

The witnesses cover every permitted transcript length and wire lengths
from zero through 64, including a wire span at the digest address and
distinct input secrets. They establish valid inputs and buffer geometry.
Machine execution remains conditional on the ABI and platform grants.

## Built code and vectors

The [checker](../../tests/verification/check_on_fin_linked.py) binds
the TLS dispatcher call and both outgoing calls to the same linked
artifact. The [Lean generator](../../tests/verification/QuicOnFinReferenceVectors.lean)
produces 426 inputs. The [harness](../../tests/verification/quic_on_fin_vectors.c)
checks all 8,448 arena bytes and the status for a valid MAC, a one-bit
mismatch and lengths 0, 31, 33 and 64 at eight wire alignments.
The [slice runner](../../tests/verification/check_on_fin_linked_vectors.py)
executes all seven linked core images on Linux, using QEMU for ARM64
and RISC-V. Native macOS and Windows loader behavior is outside this test.
