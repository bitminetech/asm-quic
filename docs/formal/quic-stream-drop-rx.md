# quic_stream_drop_rx

The routine accepts an aligned state arena pointer and a pointer to an aligned,
readable little-endian 64-bit state-relative stream offset. For a live stream
slot, it detaches and frees each receive fragment in chain order and returns
zero. The input offset and other stream fields are preserved. An empty chain
preserves the state bytes.

The [independent reference](../../lean/Reference/QuicStreamDropRx.lean)
requires a finite, duplicate-free chain of allocated receive fragments.
Each release reads the next offset from the current fragment, updates the
stream's head, and applies the independent heap-free transition. The proof
carries forward ownership of the remaining fragments as the allocator merges
free buddies. It uses the ETHLIB byte-order interface.

## Linked proofs

The [ARM64](../../lean/Proofs/QuicStreamDropRxARM64.lean) and
[x86-64](../../lean/Proofs/QuicStreamDropRxX86.lean) modules prove
`linux_equal`, `macos_equal` and `windows_equal`. The
[RV64 module](../../lean/Proofs/QuicStreamDropRxRISCV64.lean) proves
`linux_equal`. Each theorem establishes `Baseline.Equal` through the first
return. Public inputs include the chain offsets and allocator topology.
The trace is independent of payload bytes and the used-byte count.

Each loop iteration advances the stream head before entering
[quic_heap_free](quic-heap-free.md). The caller proves the allocator's
entry conditions from the updated arena and the stack word holding the
detached offset. The callee's return preserves the saved state, stream
address and return information. The proof bounds execution by
`32 + 2424 * segment_count` retired instructions, including nested execution.

The [binding check](../../tests/verification/check_nested_calls.py)
compares both incoming argument setups, the wrapper image, the direct call
and its continuation against each linked artifact. It requires matching
callee evidence for the same artifact, source and target. RV64 includes
the two bytes beyond the final compressed instruction in its fetch image.

The [vector harness](../../tests/runner/stream_drop_rx_image_vectors.c)
checks empty and populated chains, coalescing, repeated calls and guard
words across ordered and randomized heap layouts.
