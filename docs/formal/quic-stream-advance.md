# quic_stream_advance

The [stream requirements](../reference/streams.md#function-quic_stream_advance)
specify the send queue, ACK intervals and FIN metadata. The
[reference](../../lean/Reference/QuicStreamAdvance.lean) uses the pinned
stream layout, the shared little-endian readers and the
[contiguous prefix rule](../../lean/Reference/QuicStreamAcknowledged.lean).
Its state transition uses stable deletion from the ACK list and ordered
buddy releases. A gap stops prefix extension. A partially covered chunk
stays allocated. A FIN acknowledgment becomes effective only after every
written byte has been acknowledged.

## Entry and ownership

The caller supplies an exclusive, aligned state arena of independently
established extent and a separate aligned eight-byte little-endian slot
offset. The heap, live slot and finite, distinct send chain satisfy the
[contract](../../lean/Expected/QuicStreamAdvanceContract.lean). The queue
base plus the sum of the chunk lengths fits in 64 bits. The proof permits
any contents of up to six active intervals, including overlaps. The sender
maintains their ordering and exactness for transport use.

The caller and loader provide the platform ABI, linked code and return
sites under a common slide, instruction and data permissions, stack
space and exclusive use of the writable regions until return. These are
entry obligations at both calls from `quic_stream_acked`. There are no
callbacks or external operations. The only status is zero. Each released
allocation belongs to the retired prefix. The heap retains every other
live allocation, and the borrowed offset word stays unchanged.

## Execution and disclosure

The [ARM64](../../lean/Proofs/QuicStreamAdvanceARM64.lean) and
[x86-64](../../lean/Proofs/QuicStreamAdvanceX86.lean) proofs supply
`linux_equal`, `macos_equal` and `windows_equal`. The
[RV64 proof](../../lean/Proofs/QuicStreamAdvanceRISCV64.lean) supplies
`linux_equal`. The [expected requirements](../../lean/Expected/QuicStreamAdvanceModel.lean)
cover each execution to the first return. The proof checks the actual
arguments, grants and continuations at each call of `quic_ranges_remove`
and `quic_heap_free`. The image checks bind both caller setup windows,
calls and continuations, both nested calls, both callee images and the
RV64 fetch padding.

The trace bound is 768 instructions plus 2,448 per input chunk. Equal
public inputs give equal instruction and data-address traces and equal
cost under the architectural event timing model. Public inputs include
the buffer and code locations, arena extent, slot offset, queue offsets,
sizes and base, written and acknowledged positions, active ACK intervals,
FIN acknowledgment bit, heap bounds, block membership and free-list order.
Payload, key material and unrelated flags remain private. The caller must
protect these during preparation, scheduling and subsequent use of state
and stack storage. The timing result concerns modeled events only.

The [direct vectors](../../tests/runner/stream_drop.c) compare the complete
arena, input and guards under the [Linux harness](../../tests/verification/stream_drop_linux.sh).
