# Stream lookup

The [requirements](../reference/streams.md#function-quic_stream_find) and
[Lean reference](../../lean/Reference/QuicStreamFind.lean) specify the first
matching stream offset in a finite list. A miss returns the all-ones sentinel.
The [contract](../../lean/Expected/QuicStreamFindContract.lean) binds the
lookup result, memory frame, return state, termination bound and public trace.
The caller supplies the layout, acyclic list, ownership and valid extents.

The [linked images](../../lean/Expected/QuicStreamFindImages.lean) bind both
calls from `quic_peer_stream` and their result loads on every target. The
[trace model](../../lean/Expected/QuicStreamFindTrace.lean) records instruction
offsets and lengths. The Linux RV64 fetch image includes the two bytes after
the final compressed return. The loader must preserve those bytes.

The `equal` statements cover Linux, Windows and macOS on
[x86-64](../../lean/Expected/QuicStreamFindX86.lean) and
[ARM64](../../lean/Expected/QuicStreamFindARM64.lean), and Linux on
[RV64](../../lean/Expected/QuicStreamFindRISCV64.lean).
