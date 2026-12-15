# quic_stream_drop

The [stream requirements](../reference/streams.md#function-quic_stream_drop)
and the pinned stream and buddy allocator layouts define this internal
operation. The [reference](../../lean/Reference/QuicStreamDrop.lean) uses
the same ETHLIB little-endian decoding and heap release transition as
[receive cleanup](quic-stream-drop-rx.md). Each send fragment is detached
before release. Even an empty queue requires clearing the tail and lost
range count. Receive fragments remain live until `SF_RX_DONE` is set.

The input is an exclusive aligned arena and a separate aligned eight-byte
offset word. The caller supplies a valid live stream slot and two finite,
disjoint chains of allocated blocks. All other resources remain owned.
The caller provides stack space for both cleanup routines and the nested
allocator, protects the return sites and linked code, and provides the
platform's instruction and data memory grants. The only status is zero.
There is no external interaction or recoverable failure.

## Execution and disclosure

The [ARM64](../../lean/Proofs/QuicStreamDropARM64.lean) and
[x86-64](../../lean/Proofs/QuicStreamDropX86.lean) modules prove
`linux_equal`, `macos_equal` and `windows_equal`. The
[RV64 module](../../lean/Proofs/QuicStreamDropRISCV64.lean) proves
`linux_equal`. The [contract](../../lean/Expected/QuicStreamDropModel.lean)
quantifies over execution to the first return. It checks the caller frames,
every heap release and the optional receive invocation against the actual
machine state. The linked image check covers both incoming setup windows,
calls and continuations, both nested edges, the callee images and the
final RV64 fetch padding.

The public key contains buffer and code locations, extent, stream offset,
ordered chain offsets, the receive completion bit, heap bounds, block
membership and free-list order. The proof bounds the instruction count
by 96 plus 2,424 per input fragment and proves identical instruction and
data-access traces for equal public keys. The caller must protect payloads
and unrelated fields when preparing inputs, scheduling the call and using
the resulting state. Those application actions lie outside this claim.

The [direct vectors](../../tests/runner/stream_drop.c) exercise the
linked cleanup and reset paths using the
[Linux harness](../../tests/verification/stream_drop_linux.sh).
