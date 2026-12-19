# quic_ack_frame

The [caller](../reference/packets.md#function-quic_ack_frame) grants
two read-only inputs and exclusive access to the packet and result word.
It supplies one to twelve initialized, descending, separated intervals.
The [input relation](../../lean/Expected/QuicAckFrameData.lean) leaves
the rest of the record unconstrained. Code, stack, register initialization,
return site and address mapping must satisfy the platform entry conditions
for the full call.

## Result and work

The [reference](../../lean/Reference/QuicAckFrame.lean) returns an empty
list below 40 bytes of room. The writer then preserves every packet byte
and stores zero in the result word. Otherwise it emits the shortest ACK
encoding from ETHLIB and stores the offset of the first byte after the
frame. Both paths return status zero. The [packet proof](../../lean/Proofs/QuicAckFramePacket.lean)
preserves bytes outside the written interval, including any prefix
assembled by the caller.

The [linked map](../../lean/Expected/QuicAckFrameLinked.lean) covers
the incoming setup and continuation in `quic_frames_out` and six direct
call sites for `quic_vput`. Four integer fields precede up to eleven
gap and range pairs. Each child receives an eight-byte capacity.
The [execution relation](../../lean/Expected/QuicAckFrameExecution.lean)
stops at the first return. Each nested transition requires the child
entry conditions, its checked execution and a unique result. The
[contract](../../lean/Expected/QuicAckFrameMachine.lean) bounds the
entire path by 4,096 modeled instructions, charging 62 for each child.
The x86-64 stack grant includes the extra nested return slot.

## Disclosure

Equal public addresses, request words, receive timestamp and initialized
ranges give equal instruction and access traces, including the child
traces. Packet contents, unused inputs and initial scratch contents
may differ. The caller is responsible for the timing of invocation,
the classification of ACK metadata and the use of the encoded packet.
The timing claim concerns costs derived from the architectural trace.
It excludes physical timing effects outside the instruction model.

The target proofs are [ARM64](../../lean/Proofs/QuicAckFrameARM64Equal.lean),
[x86-64](../../lean/Proofs/QuicAckFrameX86Equal.lean) and
[RV64GC](../../lean/Proofs/QuicAckFrameRISCV64Equal.lean).
