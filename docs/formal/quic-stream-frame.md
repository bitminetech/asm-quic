# quic_stream_frame

The [STREAM writer](../reference/packets.md#function-quic_stream_frame)
takes a packet cursor, a stream and a byte budget. The
[reference](../../lean/Reference/QuicStreamFrame.lean) decides admission,
validates the 48-bit recovery offset and selects a payload length.
A denied request and an empty request without FIN both report two zero
lengths. A FIN with no data can use the last five bytes of a packet when
the stream ID and offset each fit in one byte.

## Bytes, capacity and rollback

The [capacity proof](../../lean/Proofs/QuicStreamFrameBounds.lean)
characterizes status 1. An admitted, representable request with data
needs the header and at least one payload byte. An empty FIN needs only
the header. Twenty bytes suffice to rule out a capacity error.
The [encoding proof](../../lean/Proofs/QuicStreamFrame.lean) covers the
header length, FIN, valid stream span and packed recovery fields.

The [delivery contract](../../lean/Expected/QuicStreamFrameData.lean)
specifies the exact wire prefix, the two report words on success and
all 160 packet bytes. The reader can copy a provisional prefix before
rejecting a later queue link. On failure the
[rollback proof](../../lean/Proofs/QuicStreamFrameReaderResult.lean)
preserves the state outside the writable buffer and the private stack.
The leading skip bytes are preserved in all cases.

## Execution and disclosure

The [link checker](../../tests/verification/check_stream_frame_linked.py)
binds the caller in quic_stream_out and seven nested calls to one runner.
It checks the admission gate and its ring dependency, the two varint
writes, the two-byte length, the queue read, the recovery reference
and the packet flags. Each [route](../../lean/Expected/QuicStreamFrameExecution.lean)
covers fetched writer instructions and applies the callee theorem to
the live call state. Every admitted execution has a unique first return
and restores the required ABI state. The bound including the calls is
24 times the arena extent plus 8 times the requested count plus 600.

The [two-run proof](../../lean/Proofs/QuicStreamFrameDecision.lean)
fixes the linked loads, memory layout, request, stream and admission
fields, and the declared public queue headers. The [reader proof](../../lean/Proofs/QuicStreamFrameReaderPublic.lean)
uses the provenance conditions for visited headers. Payload bytes may
vary. Both runs have the same status, report lengths, packet update
function and nested trace. The wire payload is an intended output.
The caller must protect it before transmission.

| Targets | Expected machine | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicStreamFrameX86Machine.lean) | [Equal](../../lean/Proofs/QuicStreamFrameX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicStreamFrameARM64Machine.lean) | [Equal](../../lean/Proofs/QuicStreamFrameARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicStreamFrameRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicStreamFrameRISCV64Equal.lean) |

The [examples](../../lean/Proofs/QuicStreamFrameWitness.lean)
instantiate call destinations, geometry, decoded inputs and reference
outcomes for both payload fills, deferral, insufficient room and an
invalid request. They do not construct a full loaded guest. Execution
assumes the specified code, permissions and platform grants.

The [Lean generator](../../tests/verification/QuicStreamFrameReferenceVectors.lean)
produces 1,236 records covering all cursor alignments, varint boundaries,
exact fits, payload clipping, admission decisions and malformed queues.
The [harness](../../tests/verification/quic_stream_frame_vectors.c)
compares each record under two output fills. The
[linked test](../../tests/verification/check_stream_frame_linked_vectors.py)
checks the registered fetch digest and runs each target's extracted
core bytes on Linux.
