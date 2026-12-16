# Retiring a sent packet

The [byte reference](../../lean/Reference/QuicRecordGone.lean) uses ETHLIB
little-endian conversion and the asm-quic connection, packet-space and
sent-record layouts. It clears the live bit and performs saturating
subtraction before applying any frame effects. The
[ordered transitions](../../lean/Reference/QuicRecordGoneProgress.lean)
apply one handler at a time to the resulting state. The acknowledgment
path records the released queue prefix. The loss path schedules retries
without releasing chunks. A successful retirement returns zero and records
each released offset once. Those offsets are unallocated in the final heap.

## Who supplies the entry conditions

The caller supplies a [live occupied record](../../lean/Requirements/QuicRecordGone.lean)
in a disjoint ring allocation, an independently established state extent,
a read-only 24-byte request and exclusive access for the call. It supplies
the [layout and ownership invariants](../../lean/Expected/QuicRecordGoneContract.lean)
for each reachable reference prefix, including the queue, range and slot
conditions of the next frame. The [ring placement](../../lean/Expected/QuicRecordGoneResident.lean)
keeps the record beyond the slot tables. The loop proves the exact
arguments, memory grants, caller setup and continuation for each call.
A stale stream reference is a permitted input.

The loader supplies executable code and the ISA-specific CPU, mapping and
ordinary RAM grants. The stack must remain separate from the state,
request and code. Including the incoming return slot and the largest
nested handler, the reservation is 408 bytes on x86-64, 448 on ARM64 and
512 on RV64. There are no concurrent writes, callbacks or OS operations.
The enclosing function owns publication and rollback of provisional state.

## Execution and observation

The [baseline](../../lean/Expected/QuicRecordGoneModel.lean) quantifies over
executions through the first return. Its checked history includes each
memory access and nested call. For an arena of `n` bytes the bound is
`160 + 6 * (2240 + 2448 * n)` modeled steps. There are at most six frames.
A queue cannot contain more distinct allocated offsets than the arena
has bytes.

The [public projection](../../lean/Expected/QuicRecordGonePublic.lean)
includes buffer geometry, connection and record addresses, ACK mode,
flight and eliciting flags, the flight subtraction comparison, packet
number space, zero-count test and frame count. At each reference prefix,
the comparison uses the selected [ACK](quic-ref-acked.md) or
[loss](quic-ref-lost.md) handler's own public inputs. Matching projections
give identical histories, including addresses and branches. Timing covers
costs determined by this history under the target's value-independent
instruction timing assumption. Callers protect private inputs during
preparation and control invocation timing and result use.

The [linked images](../../lean/Expected/QuicRecordGoneArtifact.lean) include
the setup and return windows in `quic_on_ack` and `quic_detect_loss`.
The artifact check compares all three callees, their destinations and
continuations, and the two bytes following the compressed RV64 return
that the fetch model can read. All placements share one load slide.

## Registered statements

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicRecordGoneARM64.lean) | [Theorems](../../lean/Proofs/QuicRecordGoneARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicRecordGoneX86.lean) | [Theorems](../../lean/Proofs/QuicRecordGoneX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicRecordGoneRISCV64.lean) | [Theorem](../../lean/Proofs/QuicRecordGoneRISCV64.lean) |

The target-qualified names are `linux_equal`, `macos_equal` and
`windows_equal` where applicable. The [reference vectors](../../tests/verification/QuicRecordGoneVectors.lean)
exercise accounting, order and saturation. The [Linux vectors](../../tests/runner/stream_ack_ranges.c)
compare retirement to explicit handler calls using the same input state.
