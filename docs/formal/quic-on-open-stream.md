# quic_on_open_stream

The [handler requirements](../reference/streams.md#function-quic_on_open_stream)
cover a checked open event, an initialized arena and a separate action list.
The [reference](../../lean/Reference/QuicOnOpenStream.lean) composes handle
lookup, stream creation, ID assignment and notification. Its
[preconditions](../../lean/Requirements/QuicOnOpenStream.lean) include valid
stream ownership, free-slot and opening history invariants for an active
connection. The stream history determines the assignment order under the
peer's bidirectional stream limit.

## Outcomes

If a slot is available on an active connection, creation and ID assignment
can succeed even when the action list is full. The handler returns zero and
preserves that list. On rejection the handler leaves the arena unchanged.
It appends a 40-byte notification with a zero stream handle, copies the
connection handle and tag from the event and returns zero. If the record
does not fit it returns one and preserves both state buffers.

## Checked execution

The [machine contract](../../lean/Expected/QuicOnOpenStreamMachine.lean)
covers the first return, status, arena and action bytes, memory outside
the permitted writes, ABI preservation and trace agreement. The
[linked windows](../../lean/Expected/QuicOnOpenStreamLinked.lean)
cover the incoming event dispatch and calls to [lookup](quic-lookups.md),
[creation](quic-stream-new.md), [ID assignment](quic-assign-ids.md) and
[action allocation](quic-action.md). Each child starts at the state
produced by the caller. Its return feeds the next instruction.

| ISA | Independent statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnOpenStreamARM64Platform.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnOpenStreamARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnOpenStreamX86Platform.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnOpenStreamX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicOnOpenStreamRISCV64Platform.lean) | [linux_equal](../../lean/Proofs/QuicOnOpenStreamRISCV64Complete.lean) |

## Resources and disclosure

Keep the three buffers, stack and code disjoint. Supply 256 bytes below
the entry stack pointer on ARM64, 208 on x86-64 and 288 on RV64, including
nested calls. Protect the x86-64 return address separately. The RV64
instruction grant includes two bytes past the final compressed return.
The bound is 128 instructions plus the creation and ID assignment bounds.

The [public projection](../../lean/Expected/QuicOnOpenStreamContract.lean)
includes the buffer layout, handle lookup path, active status and selected
slot. Success also exposes role, credit, opening count, slot order and
pending flags. Rejection exposes the action count. Equal projections
with equal buffer descriptors give identical instruction and memory
access traces. The caller protects private state and retired stack data.

The [direct vectors](../../tests/verification/quic_on_open_stream_vectors.c)
check the whole arena, event and action buffer in 1,920 cases per target.
The [Linux harness](../../tests/verification/check_on_open_stream_linux.sh)
exercises both roles, all eight occupancy masks, four credit settings,
five handle and connection cases, three capacity boundaries and two owners.
