# Acknowledging a sent frame reference

The [reference](../../lean/Reference/QuicRefAcked.lean) uses the sent-ring
format from `include/state.inc` and the stream acknowledgment rules in
RFC 9000 §3.1 and RFC 9002 §6. A STREAM or RESET_STREAM reference
selects a live stream by index and generation. Unknown tags and stale
references leave the arena unchanged. RESET_STREAM updates the selected
flags word. STREAM forwards the slot offset, 48-bit data offset, 16-bit
length and low FIN bit to [stream acknowledgment](quic-stream-acked.md).
The returned status is zero in every case.

## Entry and ownership

The [caller obligations](../../lean/Expected/QuicRefAckedContract.lean)
include a valid arena and heap, the reference and stream-table layout,
and a separate aligned little-endian 64-bit reference offset. Only the
live STREAM case requires the send queue and range invariants for the
decoded request. The caller retains the input word and all allocations
except the prefix released by stream advancement. The wrapper owns a
temporary four-word request on the stack. The slot lookup writes its
first word before the wrapper supplies the remaining three.

The platform supplies the core ABI, ordinary accessible memory, linked
code and continuations under a common slide, and the required register,
translation and fetch grants on RV64. The caller provides disjoint code,
stack and argument regions and exclusive access during execution. No
callback, pending I/O or asynchronous access may race these operations.
The helper leaves no outstanding access after return.

## Execution and disclosure

The [requirements](../../lean/Expected/QuicRefAckedModel.lean) quantify
over raw executions through return. Each of the four paths has a checked
instruction history. The proof establishes each reached child's entry
conditions and uses the child's ISA execution at the linked call site.
The artifact check covers setup and continuation in `quic_record_gone`
and all three outgoing calls, child images and return addresses.
The instruction bound is 2,176 plus 2,448 per input send-queue chunk.
Including nested frames and the incoming return slot, the stack grant
is 280 bytes on x86-64, 320 on ARM64 and 368 on RV64.

The [public inputs](../../lean/Expected/QuicRefAckedPublic.lean) include
the buffer geometry, frame address and tag. The selected route adds the
lookup path and addresses, the reset word address or the stream child's
public inputs as applicable. Equal public inputs imply equal histories,
including child calls, branches, fetches and data accesses. Timing is
proved for costs determined by those histories. The platform must
provide value-independent timing for the modeled instructions. The
caller protects private data during setup and subsequent use.

## Registered statements

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicRefAckedARM64.lean) | [Theorems](../../lean/Proofs/QuicRefAckedARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicRefAckedX86.lean) | [Theorems](../../lean/Proofs/QuicRefAckedX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicRefAckedRISCV64.lean) | [Theorem](../../lean/Proofs/QuicRefAckedRISCV64.lean) |

The target-qualified names are `linux_equal`, `macos_equal` and
`windows_equal` where applicable. The [direct vectors](../../tests/runner/stream_ack_ranges.c)
exercise the linked helper through the [Linux harness](../../tests/verification/check_stream_lost_linux.sh).
