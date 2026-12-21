# quic_packet_build

The [packet builder](../reference/packets.md#function-quic_packet_build)
constructs one unprotected packet at an offset in a 1,200-byte datagram.
The [reference](../../lean/Reference/QuicPacketBuild.lean) selects a
short, Handshake or Initial header. It reserves two bytes for Length in
a long header. The packet finisher fills those bytes later.

The packet record's payload count at offset 16 determines whether the
caller has a packet to finish. If the count is zero, the next packet
number stays unchanged. An oversized Initial token stops the builder
before frame selection and leaves both counts at zero. In either case
the caller must ignore provisional bytes. For a nonempty payload the
builder advances the number exactly once.

## Execution and disclosure

The [machine contract](../../lean/Expected/QuicPacketBuildMachine.lean)
requires a unique first return, zero status and restoration of the
core ABI. It checks the complete 160-byte record, header bytes, reserved
Length gap, payload, stream changes, recovery limits and connection
credit. The builder preserves earlier packets and leaves at least 16 bytes
for authentication. The [budget](../../lean/Expected/QuicPacketBuildBudget.lean)
includes all child executions and charges 24,000 instructions plus 32 per
stream slot and the application writer's scan bound.

The [link checker](../../tests/verification/check_packet_build_linked.py)
matches the caller in `quic_datagram` and the calls to `quic_space`,
`quic_zero`, `quic_vput` and `quic_frames_out` to the same linked runner.
The proofs assume the stated load, executable image, memory, ownership
and ABI conditions at entry. The caller must provide a valid connection,
number space and queue layout.

Two executions agree on the public buffers and scalar fields, loaded
call sites, frame layout, stream scheduling fields and designated queue
header metadata. They may differ in connection ID bytes, token bytes,
frame payloads and previous contents of the packet record. The proofs
establish identical architectural instruction and data access traces,
including nested calls. The timing result covers costs computed from
these traces.

| Targets | Contract | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicPacketBuildX86Machine.lean) | [Equal](../../lean/Proofs/QuicPacketBuildX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicPacketBuildARM64Machine.lean) | [Equal](../../lean/Proofs/QuicPacketBuildARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicPacketBuildRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicPacketBuildRISCV64Equal.lean) |

## Concrete checks

The [examples](../../lean/Proofs/QuicPacketBuildExamples.lean) supply
linked destinations, memory, geometry and queue loans for four paths
with two byte values. They cover a short packet with six references,
an Initial with a one-byte token, an oversized token and an empty
Handshake. These witnesses exercise the input and result predicates.
The machine theorems separately assume the platform entry grants.

The [Lean generator](../../tests/verification/QuicPacketBuildReferenceVectors.lean)
produces 2,586 cases. The [linked test](../../tests/verification/check_packet_build_linked_vectors.py)
runs the extracted core bytes from each of the seven runners on Linux,
using QEMU for ARM64 and RV64. The [harness](../../tests/verification/quic_packet_build_vectors.c)
compares the resulting state, record and datagram with the reference
under two fills.
