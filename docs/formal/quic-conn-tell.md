# quic_conn_tell

The [connection notifier](../reference/node.md#function-quic_conn_tell)
takes a state base, a connection offset, a reserve and an action list.
The offset and reserve arguments point to little-endian words. The
[reference](../../lean/Reference/QuicConnTell.lean) chooses a plan from
the phase, flags, role and available space.

A pending CONNECTED needs 216 bytes. If the action fits, the notifier
publishes it before visiting any streams. Otherwise the notification
stays pending. A closing connection needs 48 bytes for CLOSED or
DIAL_FAILED. An unknown inbound connection clears the pending termination
without writing a record.

## Traversal and memory

The [machine contract](../../lean/Expected/QuicConnTellMachine.lean)
requires a unique first return, zero status, ABI restoration and exact
agreement on the action suffix and connection cursor. The proofs preserve
the old action prefix, the unused suffix and storage outside the state,
action list and stack scratch area.

The [input predicate](../../lean/Expected/QuicConnTellData.lean) requires
a live directory without duplicate slots, disjoint queues backed by
allocated blocks, a consistent heap and sufficient credit for the
buffered data. Each visit loads the successor before calling
[quic_stream_tell](quic-stream-tell.md). The [arena relation](../../lean/Expected/QuicConnTellChain.lean)
threads the entire updated arena through the remaining visits. A released
slot leaves the directory, and a retained slot becomes part of the prefix
for the next call. The [accounting proof](../../lean/Proofs/QuicConnTellDelivery.lean)
checks visit order, disjoint retained and released slots, capacity,
alignment, reserve and the peer stream limit.

## Execution and disclosure

The [linked checker](../../tests/verification/check_conn_tell_linked.py)
binds the incoming call from `quic_connections` and twelve call sites
to six registered children in the same runner. The execution budget
includes nested calls, directory traversal, transmit and receive blocks
and payload lengths.

The two runs agree on layout, link bindings, allocator topology, transmit
chains, cursor and [public fields](../../lean/Expected/QuicConnTellPublic.lean).
Handles, tags, socket, address bytes, key contents, payload bytes and
error codes may vary. Both runs have the same architectural instruction
and memory access trace including child calls. Timing equality applies
to costs computed from those traces.

| Targets | Contract | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicConnTellX86Machine.lean) | [Equal](../../lean/Proofs/QuicConnTellX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicConnTellARM64Machine.lean) | [Equal](../../lean/Proofs/QuicConnTellARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicConnTellRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicConnTellRISCV64Equal.lean) |

## Concrete checks

The [examples](../../lean/Proofs/QuicConnTellExamples.lean) construct
linked placements, geometry and input memory with one live stream.
For each profile and two private tags they cover 215 and 216 available
bytes, ordinary traversal, silent termination and both 48-byte terminal
records. The machine theorems assume platform entry, memory grants and
loaded executable images.

The [Lean generator](../../tests/verification/QuicConnTellReferenceVectors.lean)
provides 3,072 cases. The [linked tests](../../tests/verification/check_conn_tell_linked_vectors.py)
execute the core text from each of the seven runners on Linux, using
QEMU for ARM64 and RISC-V. They check the action storage and arena,
including a three-slot chain with partial delivery and slot release.
