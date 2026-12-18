# quic_on_stop_sending

The [stream contract](../reference/streams.md#function-quic_on_stop_sending)
takes an arena, a 24-byte request and a 16-byte outcome. The request
holds the connection offset, stream ID and application error code.
The status is zero even if the first outcome word reports a protocol
error. The second word gives the stream offset or zero.

## Reference and effects

The [reference](../../lean/Reference/QuicOnStopSending.lean) uses ETHLIB's
decoded STOP_SENDING frame and variable integers. RFC 9000 sections 3.5
and 19.5 define the request to reset the sending side. The pinned stream
layout and notification requirements at 175c61ce specify the stored codes,
flags and queue effects.

A zero offset preserves the [peer stream result](quic-peer-stream.md),
including any prefix opened before exhaustion. A repeated reset leaves the
resolved stream unchanged. The first reset stores the peer and application
codes, schedules RESET_STREAM and requests notification unless already
delivered. [Stream drop](quic-stream-drop.md) releases the transmit queue
and discards the receive queue if receive processing is complete.
Both outcome words survive the drop.

## Linked code and execution

The [link map](../../lean/Expected/QuicOnStopSendingLinked.lean) covers
the call from `quic_frames` and both nested calls, including setup and
continuation bytes. The RV64 return fetch includes the next two bytes.
The [machine statements](../../lean/Expected/QuicOnStopSendingMachine.lean)
cover every permitted execution through the first return. The
[ownership conditions](../../lean/Expected/QuicOnStopSendingOwned.lean)
let the handler lend the updated arena and the second outcome word to
the drop call. The [independence proof](../../lean/Proofs/QuicOnStopSendingIndependence.lean)
compares status, outcome and arena across placements and witnesses
for the same input bytes.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnStopSendingARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnStopSendingARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnStopSendingX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnStopSendingX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicOnStopSendingRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicOnStopSendingRISCV64Complete.lean) |

## Resources and disclosure

For N slots and T and R transmit and receive queue entries, the instruction
bound including nested calls is
`(N + 1) * (7 * N + 1832) + 9 * N + 352 + 2424 * (T + R)`.
The stack bounds including nested calls and incoming return slots are
248 bytes on x86-64, 336 on ARM64 and 384 on RV64.

The public inputs include locations and the peer lookup's directory
inputs. A resolved stream exposes its reset history. On the first reset,
notification history and the [drop inputs](../../lean/Expected/QuicOnStopSendingKey.lean)
cover the branch decisions, queue offsets, receive completion, heap layout
and free lists. The application error code and payload remain private.
Equal public inputs yield equal instruction and memory-access traces
under the target instruction timing model.

The [direct vectors](../../tests/verification/quic_peer_stream_vectors.c)
check 5,632 STOP_SENDING cases per target across both roles, two connection
indices, all occupancy masks of a five-slot table and 44 IDs. They compare
status, request, outcome, guard words and the entire arena.
