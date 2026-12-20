# quic_stream_out

The [stream scheduler](../reference/packets.md#function-quic_stream_out)
returns status zero and reports the number of committed wire bytes in a
separate word. Its [reference](../../lean/Reference/QuicStreamOut.lean)
first handles RESET_STREAM, STOP_SENDING and MAX_STREAM_DATA. A reset
stream stops there. Other streams retry lost ranges in order, retry a
lost FIN and then send new data.

## Progress and memory

The [accounting proof](../../lean/Proofs/QuicStreamOut.lean) bounds the
committed length by the caller's room and the recovery count by six.
Only newly sent payload spends stream and connection credit. Header
bytes advance the packet cursor without consuming flow credit.

Up to four lost ranges can be active. The
[retry proof](../../lean/Proofs/QuicStreamOutRetries.lean) covers a
partial send that uses all remaining room. The next attempt then stops
without committing another frame. A complete retry removes the first
range. The [deletion proof](../../lean/Proofs/QuicStreamOutDeleteLoss.lean)
specifies the count byte and all four slots, including the vacated slot.
The [RISC-V memory proof](../../lean/Proofs/QuicStreamOutRISCV64DeleteMap.lean)
relates physical stores to the virtual addresses of the count and slots.

The [delivery contract](../../lean/Expected/QuicStreamOutData.lean)
covers the stream flags, loss ranges, both send counters, all 160 packet
bytes, the reported length, the exact committed wire bytes and the
leading skip. A failed attempt leaves earlier commitments intact.
Unused output may contain provisional payload bytes. Callers must keep
the whole output private and use only the reported prefix.

## Execution and disclosure

The [link checker](../../tests/verification/check_stream_out_linked.py)
checks the incoming call in quic_app_frames and 19 nested call sites,
including the stream index, admission gate, integer encoders, recovery
metadata updates, range removal and STREAM writer. The gate's ring
dependency is checked against the same linked runner.

The [machine contract](../../lean/Expected/QuicStreamOutMachine.lean)
requires a unique first return, restored ABI state and a checked
instruction trace. The bound including nested calls is
`168 × arena size + 48 × queue.written + 6390`.
Both quantities are measured in bytes.

The [two-run relation](../../lean/Proofs/QuicStreamOutPublic.lean)
allows different payloads. The executions agree on linked loads,
layout, scheduler inputs, the packet record and public queue headers.
The proofs establish equal nested architectural traces and equal status.
This covers timing costs determined by those traces. The caller controls
invocation timing and must protect payload bytes before transmission.

| Targets | Expected machine | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicStreamOutX86Machine.lean) | [Equal](../../lean/Proofs/QuicStreamOutX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicStreamOutARM64Machine.lean) | [Equal](../../lean/Proofs/QuicStreamOutARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicStreamOutRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicStreamOutRISCV64Equal.lean) |

The [examples](../../lean/Proofs/QuicStreamOutWitness.lean) instantiate
call destinations, geometry, inputs, queue ownership and outcomes for
new data, blocked admission, recovery, reset and invalid input. They do
not construct a full loaded guest. Execution assumes the specified code,
permissions and platform grants.

The [Lean generator](../../tests/verification/QuicStreamOutReferenceVectors.lean)
produces 1,656 records spanning cursor alignment, control flags, varint
boundaries, flow credit, lost ranges and malformed queues. The
[harness](../../tests/verification/quic_stream_out_vectors.c) checks two
output fills. The [linked test](../../tests/verification/check_stream_out_linked_vectors.py)
checks the pinned fetch digest and executes each target's extracted core
bytes on Linux.
