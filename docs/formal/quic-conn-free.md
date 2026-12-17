# quic_conn_free

The [connection requirements](../reference/connections.md#function-quic_conn_free)
and [reference](../../lean/Reference/QuicConnFree.lean) specify teardown of
a live slot, including rollback of a partially initialized connection.
The caller supplies an aligned arena and a separate aligned little-endian
offset word. The connection and stream tables precede the heap. The
connection owns a finite list of distinct live streams. All nonzero
allocations being released are live, mutually disjoint and exclusively
owned, including the fragments of each stream.

## Execution

The [contract](../../lean/Expected/QuicConnFreeContract.lean) and
[machine](../../lean/Expected/QuicConnFreeMachine.lean) cover every permitted
execution from entry through the first return. The expected statements
are separate from the proof modules.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicConnFreeARM64Complete.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicConnFreeARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicConnFreeX86Complete.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicConnFreeX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicConnFreeRISCV64Complete.lean) | [linux_equal](../../lean/Proofs/QuicConnFreeRISCV64Complete.lean) |

The [linked map](../../lean/Expected/QuicConnFreeLinked.lean) covers both
incoming calls, six sites for `quic_heap_free`, the lookup by
`quic_stream_at` and the call to [stream release](quic-stream-free.md).
It includes argument setup and the instructions consuming the results.
The proof checks the entry grants for the actual children and includes
their instruction and memory traces. Code and return sites must remain
mapped and protected. The stack grant below the entry pointer is 256
bytes on ARM64 and x86-64 and 288 bytes on RV64. The x86-64 entry
return slot stays protected. RV64 requires stable instruction fetch,
address translation and ordinary RAM for the nested accesses.

When the sent ring is absent the routine skips its trailer. Otherwise
the descriptor must fit in the allocation. A nonzero history offset
requires release before the ring even when the record count is zero.
The routine clears both heap offsets in all three packet number spaces,
reads each successor before retiring the current stream, clears the
connection's owned offsets and used flag, and returns zero. All unrelated
allocations and the input word are preserved. There are no OS calls.

## Disclosure and limits

The public inputs are buffer, code, stack and return locations, sizes,
table layout, connection index, resource offsets, ring capacity, ordered
stream indices and fragment offsets, heap bounds, block membership and
free-list order. Equal public inputs give identical instruction and
data-access traces. The instruction bound is 25,000 plus 224 per stream
and 2,424 per stream fragment. Payload contents are private. The caller
must protect state and scratch storage and avoid disclosing private data
through call timing, input preparation or use of the resulting state.
Release does not erase payloads.

The [direct vectors](../../tests/verification/quic_conn_free_vectors.c)
exercise all five positions in a nonmonotonic list and all five splits of
four fragments between send and receive. They cover whole-connection
release as well as removal of a selected stream followed by teardown.
The [Linux harness](../../tests/verification/check_conn_free_linux.sh)
also covers a missing ring, empty and populated history, and constructor
rollback with a stale trailer naming an unrelated live allocation.
