# quic_frame_ack verification

The parser accepts separate state, request, packet, scratch, and result
buffers. The receive caller lends the authenticated packet and initializes
the disjoint workspace size header after packet opening has finished.
Validated ranges are inclusive and ordered from highest packet number to
lowest. All ranges reach recovery, including ranges acknowledging packets
that have already left the sent-packet ring.
[Function contract](../reference/packets.md#function-quic_frame_ack)

## Entry and return

The [reference](../../lean/Reference/QuicFrameAck.lean) uses the ETHLIB
varint decoder for [RFC 9000 §19.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.3).
[Packet validity](../../lean/Expected/QuicFrameAckPacket.lean) relates the
request, packet slice, scratch size, next packet number and negotiated
exponent to bytes in memory. The packet end must be representable.
[receiveEnd](../../lean/Proofs/QuicFrameAckSegment.lean) derives that
condition for the receive layout with an end offset at most 1,504.

The [contract](../../lean/Expected/QuicFrameAckMachine.lean) requires a
unique first return with status zero and the exact next cursor and
transport error. Truncation, range underflow and protocol violation
preserve all arena bytes. On success the parser supplies the staged request
and a nonempty, descending list of inclusive ranges. The
[recovery handoff](../../lean/Proofs/QuicFrameAckRecoveryPost.lean)
relates these words and the arena after return to the
[recovery byte transition and accounting](quic-on-ack.md).
The parser may write its output, temporary workspace, reserved stack and,
through recovery, the arena. Every other byte is preserved.

## Assumptions and observations

The external caller owns and separates the regions in the
[layout](../../lean/Expected/QuicFrameAckContract.lean), supplies valid
persistent tables and recovery storage, and excludes concurrent writers,
reentry and callbacks. The loader and platform supply the mapped images,
instruction and memory permissions, stack and ABI conditions for the
parser, decoders and recovery subtree. The machine entries below specify
the precise grants, including the nested recovery environments. Proving
the enclosing frame dispatcher establishes all these conditions is a
separate obligation.

The [cost and trace definitions](../../lean/Expected/QuicFrameAckCosts.lean)
include the nested executions. The two runs share buffer locations, the
authenticated frame slice, request, next packet number, delay exponent,
recovery batch and the public recovery metadata required by
[Batch.Agrees](../../lean/Expected/QuicOnAckBatch.lean) at valid handoffs.
The proofs give identical observations and equal costs under every
function of those observations. The caller controls preparation, invocation
timing and disclosure of results. This claim treats the frame contents as
public and leaves unrelated private bytes free to vary.

| ISA | Entry conditions | Proof | Fetch bytes |
| --- | --- | --- | ---: |
| x86-64 | [Machine](../../lean/Expected/QuicFrameAckX86Machine.lean) | [Equal](../../lean/Proofs/QuicFrameAckX86Equal.lean) | 789 |
| ARM64 | [Machine](../../lean/Expected/QuicFrameAckARM64Machine.lean) | [Equal](../../lean/Proofs/QuicFrameAckARM64Equal.lean) | 664 |
| RV64 | [Machine](../../lean/Expected/QuicFrameAckRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicFrameAckRISCV64Equal.lean) | 536 |

## Checks

The [binding check](../../tests/verification/check_frame_ack_linked.py)
matches the parser bytes, instruction boundaries, incoming call and six
outgoing sites to the [linked maps](../../lean/Expected/QuicFrameAckLinked.lean).
It requires matching registrations for both calls to `quic_v3` and the
calls to `quic_space`, `quic_vget`, `quic_v2` and `quic_on_ack`.

[Concrete witnesses](../../lean/Proofs/QuicFrameAckWitness.lean) cover
both frame types and all three rejection outcomes on seven layouts, each
with different connection bytes and range scratch contents. The
[paired inputs](../../lean/Proofs/QuicFrameAckPaired.lean) satisfy the
public agreement condition at every valid handoff. The witnesses cover
input, geometry and recovery ownership. Full platform states remain
assumptions.

The [Lean generator](../../tests/verification/QuicFrameAckReferenceVectors.lean)
emits 2,304 cases, including a 750-range ACK. The
[harness](../../tests/verification/quic_frame_ack_vectors.c) runs each with
two private fills and checks status, result, packet, request, published
ranges, guard bytes and the full 12 KiB arena. The
[linked runner](../../tests/verification/check_frame_ack_linked_vectors.py)
exercises the seven Linux, macOS and Windows core images on Linux, with
QEMU for ARM64 and RV64. Native macOS and Windows loader behavior is
outside this check.
