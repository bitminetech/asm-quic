# quic_peer_stream

The [stream contract](../reference/streams.md#function-quic_peer_stream)
takes a connection offset and a QUIC stream ID. The return status is
zero. The caller reads the transport error and stream offset from two
separate output words. An offset of zero means that no slot is returned.

## Reference and effects

The [reference](../../lean/Reference/QuicPeerStream.lean) uses ETHLIB
for the stream ID and the validity of the MAX_STREAMS limit. The local
state transition follows RFC 9000 sections 2.1, 3.2 and 4.6 and the
pinned connection and slot layouts. It checks direction before lookup
and applies opening limits only for an absent ID.

The [loop proof](../../lean/Proofs/QuicPeerStreamProgress.lean)
tracks the exact prefix opened through the requested ordinal. Each
successful creation adds a distinct live slot at the head and advances
the peer count. Exhaustion reports INTERNAL_ERROR, keeps the prefix
already opened and returns no offset. The [directory proof](../../lean/Proofs/QuicPeerStreamValid.lean)
bounds the final list by the table capacity and the updated opening
count by the advertised limit.

## Linked code and execution

The [link map](../../lean/Expected/QuicPeerStreamLinked.lean) binds
the setup, call and continuation for STREAM, RESET_STREAM, STOP_SENDING
and MAX_STREAM_DATA handling. The [machine requirements](../../lean/Expected/QuicPeerStreamMachine.lean)
cover every execution through the first return. At each call the proof
establishes the entry grants and applies the checked implementation of
`quic_stream_find` or `quic_stream_new` to the live machine state.
The [independence proof](../../lean/Proofs/QuicPeerStreamIndependent.lean)
compares equal arena and request bytes across placements, with arbitrary
prior output and stack bytes.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicPeerStreamARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicPeerStreamARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicPeerStreamX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicPeerStreamX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicPeerStreamRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicPeerStreamRISCV64Complete.lean) |

## Resources and disclosure

For a table of N slots the instruction bound is
`(N + 1) * (7 * N + 1832) + 9 * N + 192`. It includes a possible
failed creation after all available slots have been used. Calls reuse
the same stack space. The maximum footprints including callees and
incoming return slots are 216 bytes on x86-64, 240 on ARM64 and 272
on RV64.

The [public inputs](../../lean/Expected/QuicPeerStreamDisclosure.lean)
are buffer and code locations, layout, query, directory indices and IDs,
role, opening counts, limit and slot occupancy. The
[vacancy proof](../../lean/Proofs/QuicPeerStreamVacancies.lean)
derives the sequence of allocation choices from those inputs. Equal
public inputs yield equal control-flow and memory-access traces under
the target instruction timing model. The caller must keep the arena
and stack private and use only the specified result words for dispatch.

The [direct vectors](../../tests/verification/quic_peer_stream_vectors.c)
exercise both roles, two connection indices, every occupancy mask of a
five-slot table and 44 stream IDs, including the top four wire values.
They compare both result words and the entire arena.
