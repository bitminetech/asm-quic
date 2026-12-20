# Retransmission after loss of a sent frame

The [reference](../../lean/Reference/QuicRefLost.lean) applies RFC 9000
§13.3 and RFC 9002 §6 to the frame tags, offsets and pending flags in
`include/state.inc`. CRYPTO rewinds the selected send cursor only for
an active packet number space and an earlier offset. STREAM forwards
a live slot and the decoded byte range and FIN bit to
[stream loss](quic-stream-lost.md). Control frames update one pending
word. Unknown tags and stale stream references have no effect.
Every permitted call returns zero.

RETIRE_CONNECTION_ID stores the sequence number in bytes 8 through 15
of the recovery reference. The writer and loss handler use the same
little-endian word. The previous four-byte representation truncated
sequence numbers above 2^32 − 1. The runner checks both sides of that
boundary and the maximum 62-bit sequence number.

## Entry and ownership

The [input contract](../../lean/Expected/QuicRefLostContract.lean)
requires a live node whose size word agrees with its independently
established extent. The caller supplies the stream table layout, a
connection slot, a frame reference and a packet number space index
below three. The three aligned little-endian request words remain
unchanged. A live STREAM reference also requires a well-formed loss
list of at most four intervals. The caller retains all allocations.

The code, input, arena and reserved stack must be disjoint. The caller
provides exclusive ordinary memory and the required ABI, fetch and
translation grants. Linked code and continuations share one relocation
slide. No asynchronous access may race an update. The total stack
allowance including nested calls and the incoming return slot is 216
bytes on x86-64, 224 on ARM64 and 256 on RV64.

## Execution and disclosure

The [requirements](../../lean/Expected/QuicRefLostModel.lean) quantify
over raw executions through the first return. Each has a unique final
state and a checked history of at most 512 events including nested calls.
The proof establishes entry conditions for each reached callee. Linked
checks cover the setup, call and continuation in `quic_record_gone` and
the calls to `quic_space`, `quic_ref_stream` and `quic_stream_lost`,
including their destinations, code and continuations.

The [public inputs](../../lean/Expected/QuicRefLostPublic.lean) include
buffer geometry, the connection and frame addresses and the tag. CRYPTO
also exposes the space address, discard bit and cursor comparison.
Stream paths expose lookup metadata and, when selected, the flag
address or the loss helper's public range and stream inputs. Equal
public inputs give equal histories of fetches, branches and memory
accesses, including nested range operations. The timing guarantee
covers every cost determined by the history. It assumes the platform
provides value-independent timing for the modeled instructions. The
caller protects payloads and secrets during setup and subsequent use.

## Registered statements

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicRefLostARM64.lean) | [Theorems](../../lean/Proofs/QuicRefLostARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicRefLostX86.lean) | [Theorems](../../lean/Proofs/QuicRefLostX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicRefLostRISCV64.lean) | [Theorem](../../lean/Proofs/QuicRefLostRISCV64.lean) |

The target-qualified names are `linux_equal`, `macos_equal` and
`windows_equal` where applicable. The [direct vectors](../../tests/runner/stream_ack_ranges.c)
exercise the linked helper through the [Linux harness](../../tests/verification/check_stream_lost_linux.sh).
