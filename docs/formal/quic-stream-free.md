# quic_stream_free

The [stream requirements](../reference/streams.md#function-quic_stream_free)
and [reference](../../lean/Reference/QuicStreamFree.lean) describe the
release of one live stream. The reference uses the little-endian word
decoding and allocation rules of [send cleanup](quic-stream-drop.md)
and [receive cleanup](quic-stream-drop-rx.md). The heap uses zero to end
each fragment chain. The connection list uses `NONE` to end its chain of
slot indices.

The caller owns an aligned state arena and a disjoint aligned offset word.
The tables must precede the heap. The selected connection is live and its
finite list contains the selected stream exactly once. Every stream in
that list is live and belongs to the same connection. The caller grants
exclusive ownership of the two disjoint fragment chains. Code, incoming
call windows and return sites must remain mapped and protected under the
profile's load mapping. On RV64 the grants also cover translation and
instruction fetch through the last compressed return.

## Execution

The [contract](../../lean/Expected/QuicStreamFreeContract.lean) and
[machine](../../lean/Expected/QuicStreamFreeMachine.lean) cover every
execution through the first return. The registered statements and proofs
are grouped by target.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicStreamFreeARM64.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicStreamFreeARM64.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicStreamFreeX86.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicStreamFreeX86.lean) |
| RV64 | [Linux](../../lean/Expected/QuicStreamFreeRISCV64.lean) | [linux_equal](../../lean/Proofs/QuicStreamFreeRISCV64.lean) |

The proof establishes entry conditions at the actual calls to
`quic_conn_at`, both sites of `quic_heap_free`, `quic_stream_index`
and each `quic_stream_at`. It accounts for their instructions and
workspace. The writable region below the entry stack pointer spans
128 bytes on ARM64 and x86-64 and 144 bytes on RV64. The x86-64 entry
return slot remains protected. The [linked map](../../lean/Expected/QuicStreamFreeLinked.lean)
records both incoming windows, nested call preparation and result
consumption, including the two-instruction slot continuations.

Each fragment is detached before release. The routine replaces exactly
one list link, clears the used word, preserves the generation and
returns zero. The proof preserves the order of surviving streams and
ownership of every other allocation. There is no OS interaction.

## Disclosure and limits

Buffer locations and sizes, code and return locations, table dimensions,
owner, index, list order, ordered fragment offsets, heap bounds, block
membership and free-list order are public. Equal public inputs produce
identical instruction and data-access traces. The instruction bound is
160 plus 40 per preceding stream and 2,424 per released fragment.
Payloads and unrelated fields remain private. Callers must protect
state and scratch memory and avoid exposing private data through input
preparation, invocation timing or use of the resulting state. Releasing
storage does not erase its contents.

The [direct vectors](../../tests/verification/quic_conn_free_vectors.c)
exercise every position in a five-stream list and all five splits of
four fragments across the two queues. The [Linux harness](../../tests/verification/check_conn_free_linux.sh)
also checks cleanup of the remaining connection.
