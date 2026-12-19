# quic_frame_stream

The [packet contract](../reference/packets.md#function-quic_frame_stream)
takes a connection arena, an aligned request, packet bytes and a two-word
outcome. The request identifies the connection, the first byte after the
type, the exclusive packet limit and the STREAM type.

## Reference

The [reference](../../lean/Reference/QuicFrameStream.lean) uses the pinned
ETHLIB STREAM decoder. The wrapper parses the stream ID and optional offset
and length. The absent offset is zero. An absent length selects the entire
remaining packet. A truncated integer or an excessive length returns status
2 and leaves the arena and both outcome words unchanged.

A complete header supplies the [receiver](quic-on-stream-frame.md) with
the aligned payload base and a byte skip. Its protocol error occupies the
first outcome word. The wrapper writes the next frame position in the second
word and returns zero, including when the receiver reports a protocol error.

## Machine statements

The [requirements](../../lean/Expected/QuicFrameStreamMachine.lean) cover
first return, status, memory, ABI restoration, execution cost and paired
traces. The [linked images](../../lean/Expected/QuicFrameStreamLinked.lean)
specify the caller setup in quic_frames and the call to quic_on_stream_frame,
including their continuation instructions. The RV64 fetch image includes the
two bytes following the compressed return.

The [storage proof](../../lean/Proofs/QuicFrameStreamInner.lean) places the
six-word receiver request above the nested stack and confines payload reads
to the packet. The [trace proof](../../lean/Proofs/QuicFrameStreamEquiv.lean)
transfers raw first-return executions between the machine descriptions.
The receiver call separately requires its registered equality theorem,
actual machine entry, platform grants, ownership and checked trace.

Public observations depend on buffer locations and sizes, the request,
the width selectors encountered, the decoded header and the receiver's
public inputs on the call path. The cost bound includes the receiver's
directory scan, receive intervals and at most the packet capacity in
payload bytes. The [vectors](../../tests/verification/quic_frame_stream_vectors.c)
exercise optional fields, integer widths, truncation and payload alignment.
