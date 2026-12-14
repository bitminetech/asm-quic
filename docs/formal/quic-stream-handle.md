# Stream handle construction

The [reference](../../lean/Reference/QuicStreamHandle.lean) uses the stream
table's 352-byte stride. The wrapper computes a state-relative slot offset
and passes the table, offset, stride and output pointers to `quic_handle`.
The [linked images](../../lean/Expected/QuicStreamHandleImages.lean) cover
all five calls from `quic_stream_tell`. The output combines the zero-based
index with the full generation in the high 32 bits. The caller supplies a
valid slot and a distinct writable result word.

The `equal` statements cover Linux, Windows and macOS on
[ARM64](../../lean/Expected/QuicStreamHandleARM64Call.lean) and
[x86-64](../../lean/Expected/QuicStreamHandleX86Call.lean), and Linux on
[RV64](../../lean/Expected/QuicStreamHandleRVCall.lean).
The [binding check](../../tests/verification/check_nested_calls.py)
requires the callee proof from the same runner and checks every call,
destination and first instruction on return. The
[requirements](../reference/node.md#function-quic_stream_handle) specify the remaining
memory, timing and ownership assumptions.
