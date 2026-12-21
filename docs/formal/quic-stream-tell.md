# quic_stream_tell

The [stream notifier](../reference/streams.md#function-quic_stream_tell)
appends events for one live stream. The
[reference](../../lean/Reference/QuicStreamTell.lean) processes OPEN,
contiguous DATA, FIN, RESET and ACKED in order. A pending local open
waits for its ID. A receive side already marked done suppresses FIN,
including after a reset.

A DATA record takes a 32-byte prefix and a payload rounded up to eight
bytes. With exactly 40 bytes available it delivers up to eight bytes.
The notifier compacts a partially delivered segment in place and frees
each exhausted block. When the next action cannot fit, the caller retains
the events already emitted and can retry the remaining work. A completed
stream can return its slot and both remaining queues. The caller saves
the next slot before the call and reads the release flag afterwards.

## Execution and disclosure

The [machine contract](../../lean/Expected/QuicStreamTellMachine.lean)
requires a unique first return with zero status, restoration of the core
ABI and agreement with the reference on the action count, encoded suffix,
release word and [arena changes](../../lean/Expected/QuicStreamTellArena.lean).
It protects the previous action prefix and the caller's reserve. The
[accounting proof](../../lean/Proofs/QuicStreamTellDelivery.lean) relates
the delivered bytes and remaining queue to the original byte sequence.
It partitions the original receive blocks in order and proves disjointness
from the transmit chain. Peer credit stays within the 2^60 stream limit.

The [link checker](../../tests/verification/check_stream_tell_linked.py)
matches the caller in `quic_conn_tell` and all twenty calls to eight
registered functions in the same runner. The execution bound includes the
children. It depends on the number of prior slots, transmit and receive
blocks, and receive payload bytes.

Two runs agree on the layout, call bindings, allocator topology, transmit
chain and [public request and stream fields](../../lean/Expected/QuicStreamTellPublic.lean).
The payload bytes, handles, tag and reset code can differ. The proofs
establish equality of architectural instruction and memory access traces,
including nested calls. The timing result applies to costs computed from
those traces.

| Targets | Contract | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicStreamTellX86Machine.lean) | [Equal](../../lean/Proofs/QuicStreamTellX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicStreamTellARM64Machine.lean) | [Equal](../../lean/Proofs/QuicStreamTellARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicStreamTellRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicStreamTellRISCV64Equal.lean) |

## Concrete checks

The [examples](../../lean/Proofs/QuicStreamTellExamples.lean) supply
linked placements, geometry, memory and allocator ownership for each
target. They cover a missing ID, a fully reserved action list and exact
space for OPEN and FIN followed by local or peer release. The machine
theorems assume the platform entry state, memory grants and loaded images.

The [Lean generator](../../tests/verification/QuicStreamTellReferenceVectors.lean)
produces 2,200 cases. The [linked test](../../tests/verification/check_stream_tell_linked_vectors.py)
executes each runner's core bytes on Linux using native x86-64 or QEMU
for ARM64 and RV64. The [harness](../../tests/verification/quic_stream_tell_vectors.c)
compares state, actions and the release word under two fills.
