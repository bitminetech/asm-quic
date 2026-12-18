# quic_on_reset_stream

The [stream contract](../reference/streams.md#function-quic_on_reset_stream)
takes the arena, a 40-byte request and a 16-byte outcome. The request
contains the connection offset, stream ID, application error code, final
size and a final-size declaration word equal to one. The handler returns
status zero. The outcome holds the transport error and stream offset.

## Reference and effects

The [reference](../../lean/Reference/QuicOnResetStream.lean) uses ETHLIB's
decoded RESET_STREAM fields and variable integers. RFC 9000 sections 4.5
and 19.4 govern the final size. The pinned stream requirements and layout
at d4b53e93 define the queue, notification and accounting effects.

The handler preserves the [lookup result](quic-peer-stream.md) if the
stream offset is zero or the receive side has completed. Otherwise
[receive credit](quic-rx-limits.md) checks the declared final size.
Rejection leaves the post-lookup arena intact and retains the stream
offset. Acceptance advances the connection's delivered total by the
undelivered part of the final size, marks the stream complete, stores
the peer code and schedules a reset notification in place of FIN.
[Receive release](quic-stream-drop-rx.md) frees exactly the queued blocks.
Both outcome words survive release.

## Linked code and execution

The [link map](../../lean/Expected/QuicOnResetStreamLinked.lean) covers
the call from `quic_frames` and all three nested calls, including setup and
continuation bytes. The RV64 return fetch includes the next two bytes.
The [machine statements](../../lean/Expected/QuicOnResetStreamMachine.lean)
cover every permitted execution through the first return. The
[ownership conditions](../../lean/Expected/QuicOnResetStreamOwned.lean)
let the handler lend the updated arena and the second outcome word to
the drop call. The [independence proof](../../lean/Proofs/QuicOnResetStreamIndependence.lean)
compares status, outcome and arena across placements and witnesses
for the same input bytes.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnResetStreamARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnResetStreamARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnResetStreamX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnResetStreamX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicOnResetStreamRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicOnResetStreamRISCV64Complete.lean) |

## Resources and disclosure

For N stream slots and R queued receive blocks, the instruction bound
including nested calls is
`(N + 1) * (7 * N + 1832) + 9 * N + 384 + 2424 * R`.
The [stack regions](../../lean/Expected/QuicOnResetStreamContract.lean)
include the handler's saves, caller return slot and the largest nested
call requirement. The three child calls use the stack in sequence.

Public inputs include locations and the peer directory inputs. For a
resolved stream the completion bit is public. On the validation path the
receive-credit state and final size are public. The release path also
uses the [queue offsets and allocator topology](../../lean/Expected/QuicOnResetStreamKey.lean).
The application error code and payload remain private. Equal public
inputs yield equal instruction and memory-access traces under the
target instruction timing model.

The [direct vectors](../../tests/verification/quic_peer_stream_vectors.c)
exercise 61,952 RESET_STREAM cases per target. They check both roles,
directory occupancy, final-size and credit decisions, request and
outcome bytes, guards and the full arena.
