# quic_stream_acked

The [stream contract](../reference/streams.md#function-quic_stream_acked)
and [byte reference](../../lean/Reference/QuicStreamAcked.lean) describe
a local transport operation. The [logical reference](../../lean/Reference/QuicStreamAcknowledged.lean)
merges exact intervals, consumes the contiguous prefix and selects the
earliest six remaining intervals. The proof relates this policy to the
bounded in-place update. It includes the case where a seventh disjoint
interval precedes the old sixth entry. The omitted interval goes to
`quic_stream_lost` with FIN clear. FIN acknowledgment is independent of
the loss list. A reset stream ignores the request.

## Entry and ownership

The caller supplies the [input and layout invariants](../../lean/Expected/QuicStreamAckedContract.lean).
The arena has an independently established extent. It contains a valid
heap, a live aligned stream slot and a distinct send chain whose end fits
in 64 bits. The separate aligned request contains four little-endian
64-bit words. Its start plus length fits in 64 bits and FIN is zero or
one. The caller supplies coalesced, ordered ACK and loss lists within
their six and four entry capacities. Pending ACKs start above the frontier.
The proof leaves other bytes arbitrary.

The caller and platform supply the core ABI, the linked images and
continuations under a common slide, ordinary accessible memory, disjoint
stack and buffers, and exclusive writable access for the duration of the
call. This excludes conflicting callbacks, aliases and pending external
accesses. RV64 requires the declared Linux RAM mappings, instruction
fetch granules, registers and translation grants. The caller retains the
arena, the request and all allocations outside the released queue prefix.
No OS interaction or asynchronous access survives return.

## Execution and bounds

The [expected requirements](../../lean/Expected/QuicStreamAckedModel.lean)
quantify over raw executions. Each wrapper transition executes one modeled
instruction. At the linked destination and return address of a child, a
transition runs that child's ISA semantics through its return. The proof
constructs a checked history and proves uniqueness of the raw return. It
establishes child entry obligations separately for both insertion sites,
both advancement sites and the loss site. The artifact check covers the
setup in `quic_ref_acked`, all five outgoing calls and continuations, the
three child images and their fetch padding.

The bound is 2,048 instructions plus 2,448 per input queue chunk.
Including nested frames and the x86-64 return slot, the stack grant is
216 bytes on x86-64, 224 on ARM64 and 256 on RV64. The function returns
zero, preserves the request and restores the core ABI.

## Disclosure

The public key includes the request, reset and FIN acknowledgment bits,
active ACK and loss lists, addresses, arena extent, queue offsets, chunk
sizes, send base, written and acknowledged positions, heap bounds, block
membership and free-list order. Equal keys give equal histories, including
nested fetches, branches and data accesses. The timing result applies to
costs determined by these architectural histories. The platform supplies
value-independent timing for the modeled operations. The caller must
protect payloads, key material, unrelated flags and stack contents during
preparation, scheduling and subsequent use.

## Registered statements

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicStreamAckedARM64.lean) | [Theorems](../../lean/Proofs/QuicStreamAckedARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicStreamAckedX86.lean) | [Theorems](../../lean/Proofs/QuicStreamAckedX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicStreamAckedRISCV64.lean) | [Theorem](../../lean/Proofs/QuicStreamAckedRISCV64.lean) |

The target-qualified names are `linux_equal`, `macos_equal` and
`windows_equal` where applicable. The [direct vectors](../../tests/runner/stream_ack_ranges.c)
exercise the linked helper through the [Linux harness](../../tests/verification/check_stream_lost_linux.sh).
