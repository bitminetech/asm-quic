# Scheduling lost STREAM data

The [stream contract](../reference/streams.md#function-quic_stream_lost)
specifies the bounded retransmission policy for a lost STREAM frame and
an omitted range from the six-entry acknowledgement list. The
[reference](../../lean/Reference/QuicStreamLost.lean) uses ETHLIB little-endian
words and the local stream layout. The layout and retry policy are internal
to this transport. The reference uses the same range plan as the checked
[range insertion helper](quic-ranges-add.md).

## Entry and result

The caller supplies an exclusive 352-byte stream, a stable disjoint
24-byte request, and an aligned stack. The request holds two ordered u64
offsets and a FIN bit. The caller maintains the ordering and capacity
invariants of the four-entry loss list. The stream, request, stack and
immutable mapped code must satisfy the [entry requirements](../../lean/Expected/QuicStreamLostBaseline.lean).
The platform supplies ordinary RAM, the registered instruction mappings
and a valid return continuation. The RV64 model also requires coherent
translation, non-aliasing writes and protected memory outside the loans.

A reset stream stays unchanged. Otherwise a lost, unacknowledged FIN
sets only the FIN retry flag, including for an empty interval. The sender
clips the start to the contiguous acknowledgement frontier. If any bytes
remain, it passes both full-width endpoints and capacity four to
`quic_ranges_add`. Gap filling is confined to the loss list. The caller
receives status zero and keeps ownership of the stream and request.
No external effects or outstanding loans remain.

## Execution and observations

The [linked images](../../lean/Expected/QuicStreamLostImages.lean) cover the
setup, call and continuation in `quic_ref_lost` and `quic_stream_acked`,
the nested call and the fetch suffix on RV64. The proof establishes the
callee's entry conditions from the caller's live registers, memory and
stack writes. It uses a completed callee execution and restores the
caller frame through the first return. The RV64 argument also establishes
that the physical return register is present. The bound of 312 observations
includes up to 256 in the callee. Peak stack use is 128 bytes on ARM64,
136 bytes on x86-64 including return slots, and 144 bytes on RV64.

Public inputs are the addresses, request, reset and FIN acknowledgement
bits, contiguous frontier and active loss intervals. Equal public inputs
give equal instruction and data address traces, including the callee,
and equal costs under any fixed event cost function. Invocation timing,
subsequent retransmission decisions and platform timing outside this
model remain caller responsibilities.

The [reference cases](../../tests/verification/QuicStreamLostVectors.lean)
and [linked object cases](../../tests/verification/quic_stream_lost_vectors.c)
cover reset, FIN retry, clipping, coalescing and overflow on each ISA.
