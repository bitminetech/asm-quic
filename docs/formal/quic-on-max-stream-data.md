# quic_on_max_stream_data

The [stream contract](../reference/streams.md#function-quic_on_max_stream_data)
takes an arena, a 24-byte request and a 16-byte outcome. The caller has
decoded the connection offset, stream ID and advertised maximum into
three little-endian words. Status is zero on every permitted call.
Protocol errors are reported in the first outcome word.

## Reference and effects

The [reference](../../lean/Reference/QuicOnMaxStreamData.lean) uses
ETHLIB's decoded MAX_STREAM_DATA frame and QUIC variable integers.
RFC 9000 sections 4.1 and 19.10 specify the monotone credit update.
The pinned stream layout places this field at byte 120 of the slot.

A zero offset preserves the entire [peer stream result](quic-peer-stream.md),
including any prefix opened before exhaustion. Otherwise the
[slot proof](../../lean/Proofs/QuicPeerStreamResolved.lean) establishes
that the returned offset names a slot in this table. The handler
stores the unsigned maximum of the old credit and the advertised value.
The [directory invariant](../../lean/Proofs/QuicOnMaxStreamDataInvariant.lean)
covers the resulting arena. Neither path changes the two outcome words.

## Linked code and execution

The [link map](../../lean/Expected/QuicOnMaxStreamDataLinked.lean) binds
the incoming call from `quic_frames`, the handler and the nested call
to `quic_peer_stream`, including setup and continuation bytes. The RV64
fetch of the compressed return also covers the first two bytes of the
following NOP. The [machine requirements](../../lean/Expected/QuicOnMaxStreamDataMachine.lean)
cover every execution through the first return. The call proof establishes
the child's preconditions on the live machine state. The
[independence proof](../../lean/Proofs/QuicOnMaxStreamDataBaseline.lean)
compares the returned status, outcome and full arena across placements
with equal request and arena contents.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnMaxStreamDataARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnMaxStreamDataARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnMaxStreamDataX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnMaxStreamDataX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicOnMaxStreamDataRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicOnMaxStreamDataRISCV64Complete.lean) |

## Resources and disclosure

For a table with N slots the instruction bound including nested calls is
`(N + 1) * (7 * N + 1832) + 9 * N + 240`. The stack bounds including
nested calls and incoming return slots are 248 bytes on x86-64, 336 on
ARM64 and 384 on RV64.

The [public inputs](../../lean/Expected/QuicOnMaxStreamDataLayout.lean)
are the buffer and code locations and the public directory inputs of
`quic_peer_stream`. They determine the returned offset, the branch
and the address of the optional credit store. Neither credit value is
needed to determine the trace. ARM64 uses conditional select, x86-64
uses conditional move and RV64 uses an unsigned comparison and a
bit mask. Equal public inputs yield equal instruction and memory-access
traces under the target instruction timing model.

The [direct vectors](../../tests/verification/quic_peer_stream_vectors.c)
cover both roles, two connection indices, all occupancy masks of a
five-slot table, 44 IDs and five credit values from zero to the maximum
QUIC integer. They check status, both output words and the whole arena.
