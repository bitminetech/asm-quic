# quic_stream_reset_local

The [stream requirements](../reference/streams.md#function-quic_stream_reset_local)
specify the local reset transition. The [reference](../../lean/Reference/QuicStreamResetLocal.lean)
uses the pinned stream layout and delegates release of the two fragment
chains to [stream cleanup](quic-stream-drop.md). Both inputs are
eight-byte little-endian words. The arena is exclusively borrowed and
contains a live stream slot and a valid heap with distinct allocated
blocks for the two chains.

The function records the supplied application error code even on a
repeated reset. A repeated reset leaves the flags and queues alone.
A first reset marks the stream reset, requests the reset transmission
and clears pending notifications. If the receive side was open, it also
requests STOP_SENDING and marks receipt complete. Both queues are then
discarded. The ownership proof accounts for coalescing and preserves
unrelated allocations. Every permitted call returns zero.

## Execution and disclosure

The [ARM64](../../lean/Proofs/QuicStreamResetLocalARM64.lean) and
[x86-64](../../lean/Proofs/QuicStreamResetLocalX86.lean) proofs provide
`linux_equal`, `macos_equal` and `windows_equal`. The
[RV64 proof](../../lean/Proofs/QuicStreamResetLocalRISCV64.lean)
provides `linux_equal`. The [requirements](../../lean/Expected/QuicStreamResetLocalModel.lean)
cover all executions through the first return. The caller must provide
the stack space and platform permissions for the reset and its nested
calls. The proofs derive the cleanup preconditions from the actual state
at the call. The linked checks cover both callers' argument setup, call
and continuation bytes, the nested call and the loaded cleanup image.

Public inputs include addresses, extents, the stream offset, the reset
and receive-complete bits, queue offsets, heap bounds, block membership
and free-list order. Equal public inputs give identical instruction and
data-access traces. The bound is 128 instructions plus 2,424 for each
fragment in either input chain. The error code affects stored data only.
The caller remains responsible for disclosure through input preparation
or subsequent use of that data. The function performs no OS actions.

The [direct vectors](../../tests/runner/stream_drop.c) use the
[Linux harness](../../tests/verification/stream_drop_linux.sh) to check
first and repeated resets with the linked cleanup routines.
