# Requesting a stream FIN

[`quic_on_stream_close`](../reference/streams.md#function-quic_on_stream_close)
asks the sender to finish a stream after the queued bytes. The
[local reference](../../lean/Reference/QuicStreamClose.lean) uses the state
and event layouts from [the node contract](../reference/node.md) and
[state.inc](../../include/state.inc). ETHLIB leaves these internal
representations to the transport implementation.

The handler passes the state, the handle at event offset 16 and a private
output word to [stream lookup](quic-lookups.md). A zero result leaves
the node unchanged. A nonzero result identifies a live slot. The handler
sets bit 4 in the little-endian flags word at slot offset 48 and preserves
all other bits. Repeated requests are idempotent. Both paths return zero.

## Proof boundary

The [entry contract](../../lean/Expected/QuicStreamCloseLayout.lean)
requires aligned, disjoint event, state and stack regions and executable
code at the linked placements. The state layout bounds each candidate
slot before a header read. The event is stable and the state is exclusively
borrowed until return. RV64 also requires ordinary RAM, stable translation
and injective writes at the mapped addresses.

The [expected statement](../../lean/Expected/QuicStreamCloseBaseline.lean)
covers execution from handler entry through the first return to
`quic_event`. Each proof derives the child entry state from the executed
instructions and uses the checked `quic_stream` and `quic_slot` proofs.
It checks the continuation, status, modified bytes, preserved registers,
stack and frame. Equal public addresses and lookup inputs give the same
branch decisions and memory access trace even when the old flags differ.

| ISA | Targets | Maximum instructions including callees | Stack bytes including callees |
| --- | --- | ---: | ---: |
| [ARM64](../../lean/Proofs/QuicStreamCloseARM64Equal.lean) | Linux, macOS, Windows | 48 | 64 |
| [x86-64](../../lean/Proofs/QuicStreamCloseX86_64Equal.lean) | Linux, macOS, Windows | 41 | 56 |
| [RV64](../../lean/Proofs/QuicStreamCloseRISCV64Equal.lean) | Linux | 51 | 48 |

The [linked images](../../lean/Expected/QuicStreamCloseImages.lean)
include the dispatcher setup, the lookup call and both continuations.
Replay checks the instruction boundaries and encoded targets against each
linked runner. The [Linux vectors](../../tests/runner/stream_close.c)
exercise live and stale handles, repeated closes and preservation of the
surrounding state using [the assembled objects](../../tests/verification/check_stream_close_linux.sh).
