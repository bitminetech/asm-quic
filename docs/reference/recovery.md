# Loss detection and congestion control

Acks, timers, loss and NewReno.

## Contents

### Functions

- [`quic_recv_pn`](#function-quic_recv_pn): records a received packet number.
- [`quic_range_insert`](#function-quic_range_insert): inserts a range of one packet number.
- [`quic_range_remove`](#function-quic_range_remove): removes a received range.
- [`quic_ring_free`](#function-quic_ring_free): tells whether the ring of sent packets has room.
- [`quic_record_at`](#function-quic_record_at): gives a record of the ring.
- [`quic_history_reserve`](#function-quic_history_reserve): reserves outgoing packet history.
- [`quic_record_sent`](#function-quic_record_sent): records a sent packet.
- [`quic_record_gone`](#function-quic_record_gone): retires a sent packet record.
- [`quic_ring_tidy`](#function-quic_ring_tidy): drops retired records from the ring.
- [`quic_drop_space_records`](#function-quic_drop_space_records): drops the records of a space whose keys are gone.
- [`quic_ref_acked`](#function-quic_ref_acked): handles a frame of an acknowledged packet.
- [`quic_ref_lost`](#function-quic_ref_lost): handles a frame of a lost packet.
- [`quic_ref_stream`](#function-quic_ref_stream): finds the stream of a frame ref.
- [`quic_on_ack`](#function-quic_on_ack): handles an ACK frame.
- [`quic_rtt_sample`](#function-quic_rtt_sample): takes an RTT sample.
- [`quic_detect_loss`](#function-quic_detect_loss): detects lost packets.
- [`quic_cc_acked`](#function-quic_cc_acked): grows the congestion window.
- [`quic_cc_lost`](#function-quic_cc_lost): reacts to a lost packet.
- [`quic_set_loss_timer`](#function-quic_set_loss_timer): sets the loss detection timer.
- [`quic_on_loss_timer`](#function-quic_on_loss_timer): handles the loss detection timer.
- [`quic_crypto_unacked`](#function-quic_crypto_unacked): finds the first unacknowledged CRYPTO offset.

## Spec

- Document: [RFC 9002](https://www.rfc-editor.org/rfc/rfc9002).
- Section: 5 (RTT), 6 (loss detection), 7 (NewReno congestion control).

## Function `quic_recv_pn`

Records an authenticated packet number in its ACK ranges. [RFC 9000 §13.2.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-13.2.3)

### Signature

```
quic_recv_pn(space, pn, seen) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | state | 496-byte packet number space. The little-endian u64 range count is at byte 72. Twelve 16-byte slots start at byte 80. A slot holds its inclusive low and high endpoints as little-endian u64 words. |
| `pn` | input | 8-byte little-endian unsigned authenticated packet number. |
| `seen` | output | 8-byte little-endian unsigned duplicate indicator. |

### Returns

- `QUIC_OK` (0) after recording a new packet number or detecting a duplicate.
- `QUIC_INVALID_ARGUMENT` (2) if the count exceeds twelve.

### Caller must

- Align all three bases to eight bytes and provide nonwrapping, mutually disjoint buffers of their declared sizes.
- Provide exclusive writable access to the state and output. Keep the buffers disjoint from the function's code, constants and stack.
- Initialize the packet number to a value below 2⁶² and initialize the count. If the count is at most twelve, initialize all active endpoints to values below 2⁶².
- Keep active ranges in descending order, with the low endpoint at most the high endpoint and a gap of at least one missing number between consecutive ranges.
- Treat the addresses, count, authenticated packet number and active ACK range endpoints as public for architectural traces. The permitted trace disclosure is limited to authenticated packet membership and the count, adjacency, placement and address information needed to explain the executed trace.
- Protect all other packet-number-space fields, including traffic keys, and any private caller state. The result exposes only the duplicate flag and the updated ACK representation.

### Function does

- On a duplicate in the retained ranges, write one to `seen` and preserve the entire state.
- For a new packet number, write zero to `seen`, coalesce any adjacent ranges, and retain up to twelve ranges with the largest endpoint first.
- Preserve unrelated bytes and all inactive slots, including the vacated slot after a merge.
- Preserve the state, input and output on nonzero status.

### Function never

- Makes an OS call or retains a buffer.
- Reads space fields outside the count and active range slots.
- Reads the output's entry contents.

### Limits

- Examines at most twelve active ranges and shifts at most eleven pairs through one range helper.
- Uses at most 104 stack bytes on x86-64 including both return words, 112 bytes on ARM64, and 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_recv_pn`, local to its object.
- Convention: the core ABI for each ISA.
- Argument order: `space`, `pn`, `seen`.

### Reference

- [Packet range reference](../../lean/Reference/QuicRecvPN.lean) and [byte contract](../../lean/Expected/QuicRecvPNContract.lean).

### Proofs

The registered `equal` statements cover
[ARM64](../../lean/Expected/QuicRecvPNARM64.lean),
[x86-64](../../lean/Expected/QuicRecvPNX86_64.lean) and
[RV64](../../lean/Expected/QuicRecvPNRISCV64.lean).
The [linked receiver](../formal/quic-recv-pn.md) uses both range helpers
checked against the same runner and the same target.

## Function `quic_range_insert`

Inserts a singleton range in a packet number space.

### Signature

```
quic_range_insert(space, index, pn) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | state | 496-byte portable space record |
| `index` | input | pointer to an unsigned little-endian 8-byte index |
| `pn` | input | pointer to an unsigned little-endian 8-byte packet number |

### Returns

- `QUIC_OK` (0) when the index is at most the count and the count is at most 12.
- `QUIC_INVALID_ARGUMENT` (2) when the count exceeds 12 or the index exceeds the count.

### Caller must

- Supply readable input words and a readable, writable space record. Align their bases to 8 bytes and keep their extents nonwrapping.
- Borrow the space exclusively through return and keep it disjoint from the inputs, callee stack, and code.
- Initialize both input words, the count, and the active endpoint pairs.
- For a valid ACK representation, select the position where the singleton fits in descending packet-number order, disjoint and nonadjacent to its neighbors. The enclosing receiver handles duplicates and merges.
- Treat the count, index, addresses, and return state as public. Protect packet numbers and private endpoints in preparation and result use.

### Function does

- Insert the inclusive range `[pn, pn]` at the selected position and preserve the order of retained ranges.
- Retain the first 12 ranges when insertion would exceed capacity. Appending to a full array succeeds with every byte unchanged.
- Preserve unrelated bytes, including unused slots outside the result and both input words.
- Preserve the whole state on rejection.

### Function never

- Makes an OS call or retains any argument.

### Limits

- Copies at most 11 range pairs.
- Uses 8 stack bytes on x86-64 for the return word and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_range_insert`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `space`, `index`, `pn`.

### Caller obligations in `quic_recv_pn`

- On the insertion-before-current path, pass the scan index while it is smaller than the active count.
- On the append path, pass the active count as the index. Both paths enter one common call site.
- Store the index and packet number in separate aligned words in the receiver frame. The offsets from the receiver's stack pointer are 16 and 24 on x86-64, 96 and 104 on ARM64, and 112 and 120 on RISC-V.
- Maintain the space borrow and require a count at most 12. The selected index is then accepted, including the full-array discard, so the receiver can publish its unseen output of 0.
- The enclosing caller's range updates and delivery ordering remain subject to its own verification.

### Reference

- For tracking received packets, see [RFC 9000 Section 13.2](https://www.rfc-editor.org/rfc/rfc9000#section-13.2).
- The fixed-array behavior is specified by the [Lean reference](../../lean/Reference/QuicRangeInsert.lean) and [byte result](../../lean/Expected/QuicRangeInsertContract.lean).

### Development verification

- The checked representations cover the independent byte reference, the reference frame, and the arithmetic condition for success at the shared caller site.
- The decoder and linked checks cover the exact leaf instructions, both incoming setup paths in the caller suffix, and their shared continuation for the seven development executables. The deployer supplies the runtime load map and executable-byte integrity.
- The linked development `equal` theorems cover ARM64 and x86-64 on Linux, Windows and macOS, and RV64GC on Linux. They establish whole-call byte refinement, the ABI return, the whole-memory frame, and public architectural trace dependence. Official CI results remain unchecked. [Development evidence](../formal/quic-range-insert.md)

### Proofs

The registered `equal` statements cover
[ARM64](../../lean/Expected/QuicRangeInsertARM64Baseline.lean),
[x86-64](../../lean/Expected/QuicRangeInsertX86Baseline.lean) and
[RV64](../../lean/Expected/QuicRangeInsertRISCV64Baseline.lean).
The checked runner supplies the linked entry and caller bytes for each profile.

## Function `quic_range_remove`

Removes a received range.

### Signature

```
quic_range_remove(space, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | state | 496-byte packet number space record, with the little-endian u64 range count at offset 72 and 12 contiguous 16-byte range slots starting at offset 80. Each slot holds the smallest and largest packet number as little-endian u64 words. |
| `index` | input | Little-endian u64 zero-based index. |

### Returns

- `0` after removal.
- `QUIC_INVALID_ARGUMENT` (2) if the count exceeds 12 or the index is at least the count.

### Caller must

- Provide disjoint, 8-byte-aligned buffers of the declared sizes, with exclusive writable access to the space record and no address wraparound. The writable region is disjoint from code, constants, and the callee's stack.
- For an in-bounds count, provide initialized active endpoints in descending range order. Each active interval has its smaller endpoint first.
- Treat the count and index as public. Range endpoints may be private.

#### Proofs

The registered development proof ID is `equal`. The theorem suffix is
`linux_equal`, `windows_equal` or `macos_equal` for the corresponding
target. The claims cover the L0 entry through return to the continuation
in `quic_recv_pn`.

| ISA | Target profiles | Theorem namespace | Expected statements |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | `Quic.RangeRemove.X86_64` | [x86-64](../../lean/Expected/QuicRangeRemoveX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | `Quic.RangeRemove.ARM64` | [ARM64](../../lean/Expected/QuicRangeRemoveARM64Baseline.lean) |
| RV64GC | Linux | `Quic.RangeRemove.RISCV64` | [RISC-V](../../lean/Expected/QuicRangeRemoveRISCV64Baseline.lean) |

The development evidence records the build identity, linked call and return
addresses, and assumptions. [Development evidence](../formal/quic-range-remove.md)

### Function does

- Copies each active slot after the index one position toward the head, preserving range order and endpoint bytes.
- Decrements the count. The vacated slot, previously unused slots, and all bytes outside the count and shifted destinations retain their previous contents.
- Leaves the entire state unchanged on rejection.
- Takes branches and selects memory addresses using public values only.

### Function never

- Makes an OS call.

### Limits

- At most 11 range copies.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_range_remove`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `space`, `index`.

### Reference

- [Lean range deletion](../../lean/Reference/QuicRangeRemove.lean)
- [RFC 9000 Section 13.2](https://www.rfc-editor.org/rfc/rfc9000#section-13.2)

### Proof evidence

- [Development range-removal checks and scoped proofs](../formal/quic-range-remove.md)

## Function `quic_ring_free`

Tells whether the ring of sent packets has room.

### Signature

```
quic_ring_free(connection, free) -> status
```

### Arguments and outputs

- `connection`: an 8-byte-aligned readable connection value of at least 2224
  bytes, covering `C_SENT_CAP` at 0x898 and `C_SENT_COUNT` at 0x8a8 in
  `include/state.inc`. Both fields
  are little-endian unsigned 64-bit values; count includes live and gone
  records. The caller establishes the connection's accessible extent.
- `free`: a disjoint, 8-byte-aligned writable 8-byte output. The helper writes
  1 exactly when `C_SENT_COUNT < C_SENT_CAP` as unsigned values, otherwise 0.
  It reads no other connection field and does not change the connection.
- The return status is always 0 for valid arguments. Invalid pointers or
  insufficient accessible extents violate the entry requirements.

This ring-capacity rule is local to this repository. RFC 9002 describes loss
recovery but does not specify this storage representation. The independent
local Lean reference is `lean/Reference/QuicRingFree.lean`.
Development evidence and remaining proof boundaries are recorded in
[`quic-ring-free.md`](../models/quic-ring-free.md).

### Caller must

Provide the declared accessible, aligned and disjoint buffers and a valid
return address. The writable output must also be disjoint from the code and
callee stack. The caller retains ownership and prevents concurrent changes.

### Function does

Reads only the two declared connection fields, writes the complete result,
returns status 0, and preserves the connection and nonvolatile registers.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_ring_free`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: connection input, then free output.

### Proofs

Proof ID `equal` is registered for the seven core profiles in the
[Section 8 baseline](../formal/quic-ring-free.md#registered-section-8-baseline).
The registration records the theorem names, linked development builds,
runtime premises, and remaining checks. The public values are the platform
profile, addresses and extents. The only disclosed input-dependent value is
the Boolean result. The caller treats scratch register and flag clobbers
as private and controls invocation timing and use of the result.

## Function `quic_record_at`

Returns the state-relative byte offset of a slot in the sent-packet ring.

### Signature

```
quic_record_at(connection, index, offset) -> status
```

### Arguments and outputs

| Name | Role | Type |
|---|---|---|
| `connection` | input | 8-byte-aligned readable connection of at least 2216 bytes |
| `index` | input | 8-byte-aligned readable little-endian u64 |
| `offset` | output | 8-byte-aligned writable little-endian u64 |

The connection fields used are the state-relative ring base `C_SENT` at
0x890, record capacity `C_SENT_CAP` at 0x898, and oldest slot
`C_SENT_HEAD` at 0x8a0. Each is a little-endian unsigned 64-bit value.
Capacity is positive and at most 131071. The head and index are both
strictly below capacity. The index is measured from the oldest slot. A scan requires
`index < C_SENT_COUNT <= C_SENT_CAP`. Appending uses
`index = C_SENT_COUNT < C_SENT_CAP` after reserving room.

The caller establishes that the ring begins at an aligned offset and that
the full ring fits within the accessible state allocation without overflow.
The caller supplies disjoint output storage outside the inputs, code and
callee stack, retains ownership, and prevents concurrent changes. Invalid
arguments violate the entry requirements.

For valid arguments, the leaf writes
`C_SENT + 128 * ((C_SENT_HEAD + index) mod C_SENT_CAP)` and returns status
0. It reads only the three fields and the index, preserves both inputs and
the nonvolatile registers, and does not access the ring or make an OS call.
The caller adds its state base to obtain the address.

[Tracking sent packets in RFC 9002 Appendix A.1](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.1)
motivates the operation. The circular indexing and 128-byte record layout
are repository requirements modeled by
[`QuicRecordAt.lean`](../../lean/Reference/QuicRecordAt.lean).

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_record_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: connection input, index input, then offset output.

### Caller must

- Supply a live, independently established readable 2216-byte connection
  extent, a readable eight-byte index and a writable eight-byte output.
  Align them to eight bytes and keep output separate from the inputs, code,
  caller continuation and callee stack.
- Supply valid ring metadata and establish that the aligned ring fits in the
  accessible state allocation. A scan stays below the live record count.
  An append uses that count after reserving a free slot.
- Hold the inputs immutable and lend the output exclusively until return,
  including through aliases and concurrent access. Establish the core ABI
  return path and the [platform premises](../formal/quic-record-at.md#entry-and-runtime-premises).

### Function does

- Reads the four logical 64-bit little-endian input words, calculates the
  state-relative offset and writes exactly eight little-endian output bytes.
- Returns status zero and preserves both inputs, memory outside the output
  and the required callee-saved state. Executes a fixed trace of 10, 12 or
  15 instructions on x86-64, ARM64 or RV64GC respectively.

### Function never

- Dereferences the resulting offset or reads the record ring.
- Calls another function or OS operation, allocates or releases a resource,
  transfers ownership, synchronizes or leaves a pending access.
- Branches or selects memory addresses based on ring metadata, the logical
  index or previous output bytes.

### Proofs

Registered proof ID `equal` has the following development candidates. Under
`Quic.RecordAt.X86_64`, `Quic.RecordAt.ARM64` and `Quic.RecordAt.RISCV64`,
the target theorem names are `linux_equal`, `windows_equal` and `macos_equal`
for the supported OS profiles. Each discharges its corresponding
`LinuxExpected`, `WindowsExpected` or `MacosExpected` proposition.

| ISA | Profiles | Expected statements |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicRecordAtX86Baseline](../../lean/Expected/QuicRecordAtX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicRecordAtARM64Baseline](../../lean/Expected/QuicRecordAtARM64Baseline.lean) |
| RV64GC | Linux | [QuicRecordAtRVBaseline](../../lean/Expected/QuicRecordAtRVBaseline.lean) |

The [development evidence](../formal/quic-record-at.md) records the integrated
build, linked call sites, replay and remaining official checks.

## Function `quic_history_reserve`

RFC 9002 §5.1 and Appendix A.7 use the send time of the largest newly
acknowledged packet for an RTT sample if the ACK also newly acknowledges
an ACK-eliciting packet. The largest packet can be ACK-only. RFC 9002
§7.6.2 also needs acknowledgement history from every packet number space
to check the interval strictly between two lost ACK-eliciting packets.

### Signature

```
quic_history_reserve(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized portable node state, of its full configured size and alignment |
| `request` | input | Disjoint, 8-byte-aligned `QHR_SIZE` bytes containing two little-endian u64 values in order: a state-relative offset of a live connection, then the number of additional entries required |

### Caller must

- Provide an allocated sent ring and its initialized `QPH_SIZE` trailer. The ring
  has at most `C_SENT_CAP` records in chronological order from `C_SENT_HEAD`.
- Maintain count at most capacity and capacity at most the available bytes
  divided by `QPH_ENTRY_SIZE`. A nonzero offset owns a separate allocated block.
  A zero offset requires zero capacity and count.
- Provide history ordered by nondecreasing send time. Use the same monotonic
  clock for history and later sends.
- Serialize reservation, acknowledgement, loss processing and appends within the
  enclosing state operation. Publish sends only after successful reservation.
- Treat the request count, ring liveness, ack-eliciting flags, send times,
  history geometry and allocator metadata as public. Packet numbers,
  packet spaces and ACK bits may be kept private from the function's architectural
  control-flow and address observations.

### Function does

- `QUIC_OK` provides at least the requested spare capacity. A zero request or sufficient
  existing capacity leaves state unchanged.
- When room is insufficient, find the oldest live ACK-eliciting sent
  record. Reclaim the history prefix strictly before that record's send time,
  or the entire history when the ring has no live ACK-eliciting record.
  Retain all entries at the cutoff time, in any packet number space.
  Apply the same rule when the first RTT sample is unset or later than the
  record's send time.
- Compact retained entries in order, preserving every field including the ACK bit.
  If the retained suffix and requested slots need a larger block, allocate the
  smallest fitting buddy order before copying. Set capacity to the number of whole
  entries the block can hold. Publish the new descriptor and release the old block.
  The sender owns the subsequent append and count increment.
- `QUIC_BUFFER_TOO_SMALL` leaves portable state byte-for-byte unchanged when there is
  insufficient free heap capacity for the replacement while the old block is held.
  A request larger than the entire heap size in bytes also returns this status.

### Function never

- Makes OS calls or queues external effects.
- Reclaims a packet whose timestamp can supply an RTT sample enabled by a
  currently live ACK-eliciting packet, or can be strictly inside a later loss span.
- Changes any byte of the portable state on a nonzero return.

### Limits and ABI

- Heap size is a power of two between 2^16 and 2^40 bytes under `quic_layout`.
  The early slot bound, together with the old buffer's physical capacity bound,
  keeps the entry count, byte multiplication and allocator header addition in u64.
- The pressure path scans at most the live ring extent and the occupied history,
  copies at most the retained history, and needs at most one new heap allocation.
  The ARM64 frame uses 128 bytes and the RISC-V frame uses 144 bytes. On x86-64
  the caller uses 128 bytes including the incoming return address. A nested call
  adds another 8 bytes for a peak of 136 bytes. No scratch argument is required.
- Role: L0. Argument order is `state`, `request`. Allowed calls are
  `quic_heap_alloc` and `quic_heap_free`, which use the supplied state as their heap
  base.

### Reference

The [local Lean reference](../../lean/Reference/QuicHistoryReserve.lean)
defines the stable history suffix and capacity policy for this ring layout.
The [reference proofs](../../lean/Proofs/QuicHistoryReserveReference.lean)
cover RTT timestamps and acknowledgement barriers across packet spaces.

### Proofs

The `equal` proofs cover the first return through both heap calls, stable
compaction, replacement, ownership and byte rollback. See the
[proof scope and vectors](../formal/quic-history-reserve.md) and the
[ARM64](../../lean/Expected/QuicHistoryReserveARM64.lean),
[x86-64](../../lean/Expected/QuicHistoryReserveX86_64.lean) and
[RV64GC](../../lean/Expected/QuicHistoryReserveRISCV64.lean) statements.

## Function `quic_record_sent`

Records a packet after sealing. [RFC 9002 Appendix A.5](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.5)

### Signature

```
quic_record_sent(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Independently bounded node arena, including the connection and reserved sent ring |
| `request` | input | Fixed 144-byte record in the layout below |

Both buffers begin on eight-byte boundaries. The request uses the following
little-endian u64 fields, followed by six fixed reference slots.

| Offset | Field | Meaning |
|---|---|---|
| 0 | `QRS_CONN` | State-relative connection offset |
| 8 | `QRS_PN` | Packet number below 2^62 |
| 16 | `QRS_SPACE` | 0 Initial, 1 Handshake, 2 Application |
| 24 | `QRS_FLAGS` | Only SRF_ELICIT and SRF_FLIGHT may be set |
| 32 | `QRS_COUNT` | Number of initialized references, zero to six |
| 40 | `QRS_BYTES` | Sealed packet size, fitting 16 bits |
| 48 | `QRS_REFS` | Six 16-byte frame reference slots in packet order |

### Returns

- Returns `QUIC_OK`. There is no capacity failure after reservation.

### Caller must

- Check for room with [quic_ring_free](#function-quic_ring_free).
  Reserve the slot. Supply a live connection and an aligned ring disjoint from the header and
  connection. Establish the [append bounds](#function-quic_record_at),
  including a positive capacity at most 131071. The flight and eliciting
  counters must have room for this packet.
- Hold exclusive access to the arena. Supply stable input separate from the
  arena, private stack and code. Unused reference slots may contain any bytes.
- Observe the [timer preconditions](#function-quic_set_loss_timer). The
  connection and ring geometry, reference count, flags, space, timing and
  recovery fields are public. The reference contents do not select branches.
- In `quic_packet_finish`, finish sealing before replacing the expired
  payload length and Length pointer with the connection offset and sealed
  size. The request then starts at the old payload length, and the packet
  history consumer can still read the packet number, space and flags.

### Function does

- Appends one live record with the supplied packet number, current time,
  packed size, space, flags, count and exactly the initialized references.
- Adds the packet size to bytes in flight only for SRF_FLIGHT.
- For SRF_ELICIT, increments the selected space's eliciting count, records
  the send time and calls [quic_set_loss_timer](#function-quic_set_loss_timer)
  on the updated connection.

### Function never

- Reads unused reference slots or overwrites unused record bytes.
- Retains a pointer, transfers ownership, calls the OS or publishes an action.

### Effects

- All state changes remain provisional until the enclosing call succeeds.
  No concurrent mutation, callbacks or pending accesses are permitted.

### Verification

- [`equal` statements and disclosure for all seven targets](../formal/quic-record-sent.md)

### Limits

- The frame including any incoming return slot is 80 bytes on x86-64,
  96 on ARM64 and 128 on RISC-V. Including nested calls allow 152, 176
  and 192 bytes respectively. At most 96 bytes of frame data are copied.

### ABI

- Role: L0.
- Symbol: `quic_record_sent`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`. The result is a u64 status.

### Reference

- [Node state and request layout](../../include/state.inc)
- [Direct packet and timer vectors](../../tests/verification/quic_record_sent_vectors.c)

## Function `quic_record_gone`

Retires a live sent-packet record after acknowledgment or loss. Flight
accounting follows RFC 9002 Appendices B.5 and B.8. The sent-ring and
frame-reference layouts and saturating accounting are defined by asm-quic.

### Signature

```
quic_record_gone(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | aligned live node state, accessible through its established `ST_SIZE` bytes |
| `request` | input | aligned 24-byte `QRG_*` value, disjoint from state and the callee stack |

The request consists of three little-endian u64 words. `QRG_CONN` is the
state-relative offset of a live connection slot. `QRG_RECORD` is the
state-relative offset of a live record in that connection's occupied sent
ring, from the start of a 128-byte slot. `QRG_ACKED` is 1 for acknowledgment
or 0 for loss. Both offsets name already validated state subregions. The
record's packet number space is 0 through 2 and its frame count is 0 through
`SR_MAX_FRAMES` (6). The frame references and reachable connection, stream,
and heap data obey the live node invariants and the frame-handler entry
requirements. A stale stream reference is permitted.

### Caller must

- Supply the independently established state extent and a live occupied record in the connection's sent-ring allocation. Hold the exclusive state borrow through return.
- Keep the request, state, stack and loaded code separate. Provide the full nested stack allowance and the stream, range, queue and heap invariants for the next handler after each reference transition.
- Treat addresses, frame count, ACK mode, packet space, flight and eliciting flags, the subtraction comparison and the zero-count test as public. Apply each selected frame handler's disclosure policy in record order. Protect payloads, packet numbers, send times and keys during setup and result use.

### Function does

- Clears `SRF_LIVE` in the record's `SR_INFO` word, preserving every other
  bit, including a pending `SRF_ACK_BATCH`. Preserves packet number, send
  time, frame refs, and sent-ring head, count and order.
- If `SRF_FLIGHT` is set, subtracts the recorded size from `C_IN_FLIGHT`,
  saturating at zero. If `SRF_ELICIT` is set, subtracts one from
  `SP_ELICIT` of the recorded space, saturating at zero.
- Processes the frame refs once each in increasing record order, after
  retirement and both counter updates. An acknowledgment uses
  `quic_ref_acked` with the state and a borrowed frame-offset word. Loss
  uses `quic_ref_lost` with the state and a request containing the frame
  offset, connection offset and packet number space.
  Their state changes are visible to the next frame handler.
- Returns `QUIC_OK` for every permitted call. It has no external effects.

### Function never

- Writes to the request, reorders references, releases the same chunk twice or schedules an OS operation.
- Returns an error after updating the record. The enclosing operation controls publication of the changes.

### Limits

- Its own stack use, including the return address, is 128 bytes on x86-64,
  128 bytes on ARM64 and 144 bytes on RISC-V. It calls `quic_space` at most
  once directly and processes at most six frame references. The
  acknowledgment handlers may traverse and free queued stream chunks.

### ABI

- Role: L0.
- Symbol: `quic_record_gone`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`.
- Called by `quic_on_ack` and `quic_detect_loss`. Both use a dead
  record/space lookup area in their own stack frame for the request. Both
  frame handlers borrow a stack request whose first word holds the
  current frame offset. Only the loss handler reads the next two words.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-record-gone.md)
- [Reference](../../lean/Reference/QuicRecordGone.lean) and [ordered frame effects](../../lean/Reference/QuicRecordGoneProgress.lean)

## Function `quic_ring_tidy`

Drops the oldest contiguous prefix of retired sent-packet records.

### Signature

```
quic_ring_tidy(metadata, records) -> status
```

### Arguments

| Name | Role | Layout |
|---|---|---|
| `metadata` | State | Three consecutive little-endian u64 words beginning at `C_SENT_CAP`. They hold capacity, head and occupied count. |
| `records` | Input | Physical sent-record slots in 128-byte units. Bit 24 of the u64 at byte 16 in each slot is the live flag. |

### Caller must

- Supply an 8-byte-aligned readable metadata extent of at least 24 bytes and an independent 8-byte-aligned readable extent of at least `128 * capacity` bytes for the ring. Both extents must fit in the machine address space. The three direct callers obtain the ring base from the validated state-relative sent-ring allocation.
- Establish that capacity is in 1–131071, head is below capacity and occupied count is at most capacity. Count zero is valid. Other record bits are arbitrary for this helper.
- Give the helper an exclusive writable borrow of the two metadata result words. Keep the records, capacity and code stable and keep the write footprint separate from the record extent, code and return control, including through concurrent calls, callbacks and mapped aliases.
- Treat the metadata and live bits as public to the architectural control-flow and address observation model. Keep the other record bits and caller data private. The caller controls invocation timing and use of the result.
- Keep the updated words provisional under the enclosing operation’s serialization and publication rules. The enclosing operation owns failure handling and rollback of its provisional state.

### Function does

- Inspect the current head while the remaining count is positive and stop at the first live slot or zero count. Advance the head with wrap at capacity for each retired slot. Store the final head and count and return status zero.
- Keep the remaining logical slots in their original order and preserve the record allocation and all bytes outside the two result words.

### Function never

- Makes an OS call, invokes a callee, allocates, transfers ownership, releases an allocation or leaves pending access after return.
- Writes record bytes or makes an observation based on private record bits.
- Commits an external effect, consumes an event or publishes a queued action.

### Limits

- Stack use is 8 bytes on x86-64 for the caller's return slot and zero bytes on ARM64 and RV64GC.
- At most `13 * count + 15` retired instructions on entry count `count` across the three instruction streams.

### ABI

- Role: L0. Local symbol `quic_ring_tidy`. Core argument registers are rdi/rsi, x0/x1 and a0/a1, respectively. Status uses rax, x0 or a0.

### Proofs

The `equal` statements cover Linux, Windows and macOS on
[ARM64](../../lean/Expected/QuicRingTidyARM64Registered.lean) and
[x86-64](../../lean/Expected/QuicRingTidyX86Registered.lean), and Linux on
[RV64](../../lean/Expected/QuicRingTidyRVRegistered.lean).
The [linked registration](../../lean/Expected/QuicRingTidyLinked.lean)
includes calls from space discard, ACK processing and the loss timer.
The [development evidence](../formal/quic-ring-tidy.md) records earlier checks.

## Function `quic_drop_space_records`

Retires sent records during key discard or Retry.
[RFC 9002 §§6.3–6.4](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.3)
and [RFC 9000 §17.2.5](https://www.rfc-editor.org/rfc/rfc9000.html#section-17.2.5).

### Signature

```
quic_drop_space_records(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | 8-byte-aligned portable state containing the connection table and sent-ring allocations |
| `request` | input | Disjoint, 8-byte-aligned `QDS_SIZE` bytes containing two little-endian u64 values. The first is a state-relative offset of a live connection. The second is 0 for Initial, 1 for Handshake, or 2 for Application Data. |

### Caller must

- Provide a live connection at a slot boundary in the initialized connection table, entirely within the accessible state extent.
- Provide initialized sent-ring metadata and exclusive access to the connection's record allocation. The count is at most capacity and capacity is at most 131071. The head is below positive capacity. A ring with zero capacity has zero head and count.
- Provide an accessible, aligned ring allocation covering the full capacity, within state and disjoint from the connection table.
- Keep the sum of the sizes of live in-flight records consistent with `C_IN_FLIGHT`, and the outstanding ack-eliciting count of each space consistent with its live records. Order the ring from oldest to newest from its head.
- Maintain any persistent congestion history in the initialized trailer and separate allocated buffer, disjoint from the connection and record extent.
- Hold the exclusive state borrow throughout the call. Keep both buffers separate from the callee stack and loaded code.
- Treat the request fields, ring geometry, record liveness, packet number space, in-flight flag, packet sizes and in-flight accounting as public. Packet numbers, send timestamps, frame references, keys and persistent-congestion history are private.

### Function does

- Returns `QUIC_OK`.
- Clears the live bit of every live record of the selected space and clears that space's outstanding ack-eliciting count.
- Subtracts the sizes of the selected records that contributed to bytes in flight. Trims the retired ring prefix, retaining the suffix in order.
- Applies the same retirement after the caller sets the discarded flag and when Retry keeps Initial active.

### Function never

- Reports retired records to the acknowledgement, loss or frame handlers.
- Changes the discarded flag, congestion window, recovery epoch, packet number counters or persistent-congestion history.
- Makes OS calls or queues external effects.

### Limits

- Scans at most the original occupied count for retirement and at most that count again to trim the retired prefix.
- Uses at most 120 bytes of stack on x86-64 including both active return addresses, 112 bytes on ARM64, and 128 bytes on RISC-V.

### ABI

- Role: L0. Symbol is `quic_drop_space_records`, local to the linked core.
- Uses the core ABI for each ISA. Argument order is `state`, `request`.
- Calls `quic_record_at`, `quic_space` and `quic_ring_tidy`.

### Reference

- [Lean retirement transition](../../lean/Reference/QuicDropSpaceRecords.lean).
### Proofs

The `equal` statements cover all occupied records, the optional prefix trim and
the first return. See the [proof scope](../formal/quic-drop-space-records.md)
and the [x86-64](../../lean/Expected/QuicDropSpaceRecordsX86Baseline.lean),
[ARM64](../../lean/Expected/QuicDropSpaceRecordsARM64Baseline.lean) and
[RV64GC](../../lean/Expected/QuicDropSpaceRecordsRISCV64Baseline.lean) statements.

## Function `quic_ref_acked`

Handles a frame of an acknowledged packet.

### Signature

```
quic_ref_acked(state, ref_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Aligned live node state with independently established accessible extent |
| `ref_offset` | input | Aligned little-endian u64 offset of a 16-byte frame reference in state |

### Caller must

- Supply an aligned frame reference within the state. The stream table and
  heap obey the layout in `include/state.inc`. Stale generations, unused
  slots, unknown frame tags and out-of-range indices are permitted.
- For a live STREAM reference, supply the send queue, heap ownership and
  range invariants required by `quic_stream_acked`. Keep the borrowed word
  disjoint from state and stack throughout the call.

### Function does

- Resolve the referenced stream once for STREAM or RESET_STREAM. Ignore
  other tags and stale references without changing any state byte.
- For STREAM, pass the live slot offset, 48-bit start, 16-bit length and
  the low flag bit as four little-endian u64 words to `quic_stream_acked`.
  Its queue releases and retransmission decisions apply to this state.
- For RESET_STREAM, set bit 6 in the live slot's flags with
  `quic_stream_reset_acked`. Preserve every other bit and byte.
- Return `QUIC_OK` on every permitted call. Leave the offset word unchanged.

### Function never

- Makes an OS call or retains an argument pointer.

### Limits

- Own frame including the return address uses 64 bytes on x86-64, 96
  bytes on ARM64 and 112 bytes on RISC-V. The lookup and stream operation
  run in sequence. Only STREAM may traverse and free queued chunks.
- The frame offset, tag, lookup path and selected slot are public, as
  are the timing inputs of the selected stream operation. The other
  frame flag bits and unrelated state bytes remain private.

### ABI

- Role: L0.
- Symbol: `quic_ref_acked`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `ref_offset`.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-ref-acked.md)

## Function `quic_ref_lost`

Schedules retransmission of information from a lost packet under RFC 9000
§13.3 and RFC 9002 §6. The frame tags and state offsets are defined in
`include/state.inc`.

### Signature

```
quic_ref_lost(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Aligned live node state with independently established accessible extent |
| `request` | input | Aligned 24-byte `QRL_*` request disjoint from state and callee stack |

### Caller must

- Supply three little-endian u64 words in order. `QRL_REF` names the
  aligned 16-byte frame reference within state. `QRL_CONN` names its
  live connection slot within state. `QRL_SPACE` is the packet number
  space index, from 0 through 2.
- Supply the node, connection, stream table and frame layout in
  `include/state.inc`. Out-of-range indices, stale generations, unused
  stream slots and unrecognized tags are permitted.
- For live STREAM references, supply the range invariants required by
  `quic_stream_lost`. Keep state exclusively accessible during the call.

### Function does

- For CRYPTO, select the packet number space with `quic_space`. Leave
  discarded spaces unchanged. Otherwise reduce `SP_CTX_SENT` to the
  smaller of its old value and the 48-bit start in the reference.
- For MAX_DATA, MAX_STREAMS or HANDSHAKE_DONE, set `CF_MAX_DATA`,
  `CF_MAX_STREAMS` or `CF_DONE_FRAME` respectively. For RETIRE_CONNECTION_ID,
  restore the full sequence number from the little-endian u64 at byte
  offset 8 of the frame reference to `C_RETIRE_SEQ`.
- For STREAM, MAX_STREAM_DATA, RESET_STREAM or STOP_SENDING, look up
  the live slot once with `quic_ref_stream`. Ignore unsuccessful lookups.
  For STREAM, pass the 48-bit start, start plus the 16-bit length, and
  the low FIN bit to `quic_stream_lost` as three little-endian u64 words.
  For the other three tags, set `SF_MSD`, `SF_RESET_SEND` or `SF_STOP_SEND`
  respectively in the selected slot.
- Ignore other tags. Return `QUIC_OK` for every permitted invocation.
  Preserve all bytes outside the indicated updates and temporary stack.

### Function never

- Makes an OS call, transfers ownership or retains either pointer.

### Limits

- The wrapper uses 80 bytes on x86-64 including its return address, 96
  bytes on ARM64 and 112 bytes on RISC-V. The maximum including nested
  frames is 216, 224 and 256 bytes respectively. It performs at most
  one space lookup or one stream lookup followed by one loss update.
- Geometry, request words, frame tag, stream selection path, discarded
  bit, CRYPTO cursor comparison and the timing inputs of the selected
  stream operation are public. The caller protects payloads and secrets
  during preparation, scheduling and subsequent use of the updated state.

### ABI

- Role: L0.
- Symbol: `quic_ref_lost`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-ref-lost.md)

## Function `quic_ref_stream`

Looks up the live stream named by a frame ref.

### Signature

```
quic_ref_stream(state, ref_offset, stream_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Read-only well-formed QUIC state |
| `ref_offset` | input | Aligned u64 offset of the 16-byte frame ref in state |
| `stream_offset` | output | Aligned u64 stream slot offset relative to state, or zero |

### Caller must

- Supply the complete readable state extent. The state, frame ref and table
  obey the state layout and alignment in `include/state.inc`. The frame ref
  fits within the state and its index may be out of range.
- Lend a writable eight-byte output disjoint from the state, input word, code
  and callee stack.

### Function does

- Returns status `QUIC_OK` and writes zero when the unsigned frame-ref index
  is outside the stream table, the selected slot is unused, or the low 16
  bits of its generation differ from the ref generation.
- Otherwise writes the selected slot's offset, calculated using the stream
  table's state-relative placement and its 352-byte stride.
- Leaves the state and ref input unchanged.

### Function never

- Makes an OS call or retains any argument pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), zero on
  ARM64 and RISC-V.
- The lookup control flow and addresses may depend on public state layout,
  ref offset, stream index, slot usage and the generations being compared.
  Other state and frame-ref fields are private. The lookup discloses the
  result and zero status.

### ABI

- Role: L0.
- Symbol: `quic_ref_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `ref_offset`, `stream_offset`.

### Reference

- [Lean lookup](../../lean/Reference/QuicRefStream.lean) derived from this
  requirement and the asm-quic layout at `eb1d1a9e`.

### Lean equality

The `equal` statements cover all seven targets across
[ARM64](../../lean/Expected/QuicRefStreamARM64.lean),
[x86-64](../../lean/Expected/QuicRefStreamX86.lean) and
[RV64](../../lean/Expected/QuicRefStreamRV.lean).

## Function `quic_on_ack`

Handles an ACK frame under RFC 9002 sections 5, 6 and 7.

### Signature

```
quic_on_ack(state, request, ranges) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input/output | node state owning the connection and recovery allocations |
| `request` | input | pointer to an 8-byte aligned, read-only 32-byte request |
| `ranges` | input | pointer to `count` aligned range pairs, largest first |

The request contains four little-endian u64 words.

| Offset | Field | Meaning |
|---|---|---|
| 0 | connection offset | byte offset from `state` to the initialized live connection |
| 8 | space | 0 Initial, 1 Handshake, 2 Application |
| 16 | count | number of accepted range pairs |
| 24 | delay | decoded ACK delay in microseconds |

Each range contains two little-endian u64 words for the inclusive smallest
and largest packet numbers. The request and range array are separate
borrowed regions and disjoint from writable state and the callee frame.

### Caller must

- Provide the aligned request with a live connection offset and a valid space,
  plus independently accessible aligned ranges covering the accepted frame in
  descending order. Validate the ranges against sent packet numbers and decode
  the delay in microseconds.
- Own the writable connection, ring, history and callee state for the call.
  Supply the chronological packet history independently of the sent ring,
  including ACK-only packets and retired records. History may represent
  an ACK-only packet without an active ring record. Matching history and
  ring entries use the same packet number, space, and send time.
- Publish `QPH_NONELICITING` only for a finalized non-eliciting packet.
  Preserve rows required for RTT sampling at or after the oldest live
  ACK-eliciting send time, including ties and the period before first RTT.
- Supply a finite receive clock and send times no later than that clock. Set
  `CF_CWND_UNDERUSED` from the sender's congestion-window assessment before
  processing the ACK. Action capacity, amplification limits, ring exhaustion
  and pacing do not provide this evidence.

### Function does

- Advance the largest acknowledged number and update the space-qualified
  history for every accepted range, including late acknowledgements after
  ring retirement. Detach newly acknowledged records and account for their
  frame references and flight counters.
- Count an unacknowledged, positively non-eliciting covered history row
  as newly acknowledged. History contributes no frame retirement or flight
  accounting. Read the send time of the frame's largest such packet before
  setting `QPH_ACKED`. Eligibility also requires an ACK-eliciting packet
  newly acknowledged in the live ring. Initial and Handshake ignore ACK
  delay. A backwards or sentinel clock skips the sample.
- Detect and account loss using the updated RTT and history before publishing
  congestion-window growth. Pass the same pre-ACK underuse assessment to
  every growth call and then retire the processed ring prefix.
- Reset PTO backoff after new acknowledgements if the endpoint is a server,
  the client has received a Handshake ACK, or the handshake is confirmed.
  The first accepted Handshake ACK also retimes for an unconfirmed client
  when the packet has left the ring, preserving the backoff in that case.
  The Handshake largest-ACK word retains this evidence, including packet
  number zero.
- Return `QUIC_OK`.

### Function never

- Reads or writes beyond its borrowed ranges and recovery state, publishes
  an action, invokes the OS, or retains the range pointer.
- Mutates the sender's underuse assessment. The transport profile sends no
  ECN markings and has no ECN validation or congestion accounting state.
  The parser reads the wire counters of ACK_ECN for frame traversal.

### Limits

- Own stack usage is 176 bytes on x86-64 including the return address, 176 bytes on ARM64 and 192 bytes on RISC-V.

### ABI

- Role: L0. The symbol is local to its object.
- Uses the core ABI for the target ISA (ARCHITECTURE.md section 6).
- Argument order is `state`, `request`, `ranges`.

### Reference

[Lean reference](../../lean/Reference/QuicOnAck.lean)

The handler uses the `quic_space` and `quic_record_at` layout lookups,
`quic_record_gone` for retirement and frame accounting, `quic_rtt_sample`
for the estimator, `quic_detect_loss` for threshold and persistent loss,
`quic_cc_acked` for window growth, `quic_ring_tidy` for prefix retirement,
and `quic_set_loss_timer` for scheduling. Frame accounting may change
connection and stream bookkeeping and must preserve the sent-ring indices
and the pending batch bits until the growth pass consumes them. The range
array, clock, and recovery metadata used for branches and addresses are
public. Callers serialize recovery state and keep the live state and its
owned extents exclusively borrowed through completion.

The `equal` statements cover the [ACK batch reference](../../lean/Proofs/QuicOnAckBatch.lean),
including the retained history and recovery effects, the return ABI, and
paired public traces. See [x86-64](../../lean/Expected/QuicOnAckX86Machine.lean),
[ARM64](../../lean/Expected/QuicOnAckARM64Machine.lean),
[RV64](../../lean/Expected/QuicOnAckRISCV64Machine.lean), and
the [verification receipt](../formal/quic-on-ack.md) for the entry
assumptions, reference projections and linked-image checks.

The [ACK parser](packets.md#function-quic_frame_ack) supplies every range
from the validated frame and saturates unrepresentable ACK delays at
`UINT64_MAX`. The entry contract also depends on send-side history,
ring and underuse production.

## Function `quic_rtt_sample`

Updates the integer RTT estimator from one sample.

### Signature

```
quic_rtt_sample(conn, latest, ack_delay, now) -> status
```

### Arguments

| Name | Role | Type and accessible extent |
|---|---|---|
| `conn` | state | One portable connection record, `C_SIZE` bytes in [state.inc](../../include/state.inc) |
| `latest` | input | Eight-byte little-endian unsigned elapsed time in microseconds |
| `ack_delay` | input | Eight-byte little-endian unsigned acknowledgment delay in microseconds |
| `now` | input | Eight-byte little-endian unsigned sample timestamp in monotonic microseconds |

### Returns

Always returns `QUIC_OK` (0) for valid arguments.

### Caller must

- Supply 8-byte-aligned, non-wrapping extents. The writable connection is disjoint from every input, code, constants and the callee's stack. Read-only inputs may overlap each other.
- Supply the raw elapsed RTT and the acknowledgment delay appropriate to the packet number space. The ACK caller supplies zero delay outside Application Data.

### Function does

- Stores the latest raw sample. When `C_RTT_FIRST` equals `NONE`, stores `now` there, sets the minimum and smoothed RTT to the sample, and sets variance to the sample divided by two, rounded down.
- On subsequent samples, lowers the minimum with the raw sample and caps acknowledged delay at `C_P_ACK_DELAY` once `CF_CONFIRMED` is set. Subtracts the resulting delay only when it is at most the raw sample minus the updated minimum.
- Computes variance as `floor((3 * oldVariance + abs(oldSmoothed - adjusted)) / 4)` and smoothed RTT as `floor((7 * oldSmoothed + adjusted) / 8)`. For each mean the implementation subtracts the old high quotient, adds the new high quotient and subtracts one when the new remainder is smaller. This preserves one final rounding across the full unsigned 64-bit range.

### Function never

- Returns an error, calls another function, allocates storage or publishes pending work.
- Writes outside the five RTT fields or overwrites the first-sample timestamp on a subsequent sample.

### Observations

The RTT snapshot, input timing values, handshake confirmation, ACK delay cap
and invocation addresses are public at this boundary. The caller uses public
data for call preparation, invocation timing and handling the updated RTT
fields and status.

### Effects

- Reads only the argument buffers and the x86-64 return address. Writes only the connection's five RTT fields, with `C_RTT_FIRST` written on initialization.
- Makes no calls. The sole caller, `quic_on_ack`, borrows the already allocated connection and passes two aligned local words plus the node header's `ST_NOW` word. The connection table follows the fixed node header and the local words are in the caller's existing stack frame. The estimator always completes after prior ACK bookkeeping, so the call adds no failure after those effects.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_rtt_sample`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `conn`, `latest`, `ack_delay`, `now`.

### Reference

[Lean transition](../../lean/Reference/QuicRTTSample.lean), based on [RFC 9002 §§5.2–5.3](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.2), [Appendix A.7](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.7), and [verified erratum 7539](https://www.rfc-editor.org/errata/eid7539).

### Proofs

- `equal` covers the seven linked core profiles under the recorded entry and
  runtime premises. [Target-qualified Expected statements and checks](../formal/quic-rtt-sample.md#registered-section-8-development-baseline)
- On RV64, a raw sample that differs from the entry latest RTT word changes
  that word on return. [Latest RTT mutation theorem and replay](../formal/quic-rtt-sample.md#invocation-anchored-development-replay)

## Function `quic_detect_loss`

Detects lost packets in one packet number space according to
[RFC 9002 §6.1 and Appendix A.10](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.10).
The [Lean reference](../../lean/Reference/QuicDetectLoss.lean) computes the pending
deadline in mathematical microseconds and separately encodes the machine timer.

### Signature

```
quic_detect_loss(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Entire portable node-state allocation, including its aligned connection table, stream table and sent-packet ring. The extent is the size in the node-state header. |
| `request` | input | 16 aligned bytes outside the state and callee frame. Two little-endian u64 fields give a state-relative offset of a live connection and a packet number space (0 Initial, 1 Handshake, 2 Application). |

### Caller must

- Supply a live connection in the connection table and a finite current time. Keep every state-relative span within the state extent.
- Keep at most the ring capacity in occupied records. A nonempty ring has capacity at most 131071 and a head below that capacity.
- Order live records by nondecreasing send time. Each has a valid space and at most six frame references.
- Allocate the ring and history separately in the node heap after the connection and stream tables.
- End a nonempty ring with a `QPH_SIZE` trailer at `C_SENT + SR_SIZE * C_SENT_CAP`. Give the history buffer offset, capacity and count there, with count at most capacity.
- Store packet number, send time, space and acknowledgement bit in each `QPH_ENTRY_SIZE` history entry. Sort by nondecreasing send time.
- Retain every acknowledgement that could fall strictly between two eligible newly lost endpoints, including late acknowledgements, ACK-only packets and packets in other spaces. An entry may expire when no eligible live endpoint sent earlier than it remains.
- Supply the core ABI stack reservation for the detector and nested calls. Keep the request live, read-only and separate from the state and stack.
- Serialize access to the node and maintain each retirement handler's ownership and queue invariants at its position in the scan.
- Treat buffer geometry, counts, selected space, ACK presence, packet flags, eligibility and loss decisions, timer comparisons, history traversal and span decisions as public. Apply each invoked callee's disclosure policy.
- Protect raw packet numbers, send times, payloads and keys during preparation, invocation and result use, subject to the permitted disclosures.

### Returns

- `QUIC_OK` (0) after processing the selected space.
- `QUIC_INVALID_ARGUMENT` (2) for a space greater than 2. The state is unchanged.

### Function does

- Resets the selected space's loss time. If the space has a largest acknowledged packet number, considers live records in that space with packet numbers less than or equal to it.
- Declares a considered record lost when the packet number gap is at least 3, or when the packet's age reaches the loss delay. The loss delay is the greater of 1,000 microseconds and `floor(9 × max(latest_rtt, smoothed_rtt) / 8)`. When the send time is in the future, only the packet number threshold can declare loss.
- Sets the loss time to the minimum of send time plus loss delay over considered records remaining live. The timer domain ends at `UINT64_MAX - 1`. An empty set or a minimum outside that domain encodes as `NONE` (`UINT64_MAX`). Time comparisons use the mathematical age, independently of deadline encoding.
- Applies departure accounting and frame loss for each lost record. Applies the congestion event using the latest nonzero send time among the lost in-flight records.
- Computes the greatest interval between two newly lost ack-eliciting packets sent strictly after the first RTT sample, subject to no acknowledged packet from any space having a send time strictly inside the interval. An acknowledged packet at an endpoint's send time permits that endpoint. Passes a positive interval to `quic_persistent_congestion` after the congestion event.

### Function never

- Makes an OS call.

### Effects

- Preserves the request and history buffer. The caller controls publication of the updated state.
- Leaves memory outside the state and declared stack unchanged, including on failure.

### Limits

- Stack of its own is 176 bytes on x86-64 including the return address, 176 bytes on ARM64, and 192 bytes on RISC-V.
- Scans at most the entry ring count and advances through at most the entry history count. Each lost record has at most six frame callbacks.

### ABI

- Role: L0.
- Symbol: `quic_detect_loss`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `state`, then `request`.

### Proofs

- `equal` covers [ARM64](../../lean/Expected/QuicDetectLossARM64.lean) and [x86-64](../../lean/Expected/QuicDetectLossX86.lean) on Linux, macOS and Windows and [RV64](../../lean/Expected/QuicDetectLossRISCV64.lean) on Linux. The [proof scope](../formal/quic-detect-loss.md) includes retirement, both congestion calls, invalid-space rollback, bounded execution and public traces.

## Function `quic_cc_acked`

Grows the NewReno congestion window for an acknowledged in-flight packet.

### Signature

```
quic_cc_acked(cc, sent_time, size, window_underused) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cc` | state | 24-byte congestion-control view starting at `C_CC_BASE` in `include/state.inc` |
| `sent_time` | input | 8-byte little-endian unsigned monotonic time in microseconds |
| `size` | input | 8-byte little-endian unsigned acknowledged packet size in bytes |
| `window_underused` | input | 8-byte little-endian unsigned flag. Zero permits the usual recovery and growth logic. One and all other nonzero values suppress growth. |

The state view stores the 8-byte little-endian congestion window, slow start
threshold and recovery start time at offsets 0, 8 and 16.

### Returns

- `QUIC_OK` (0) when the transition succeeds or the window flag or recovery timestamp suppresses growth.
- `QUIC_INVALID_ARGUMENT` (2) when congestion avoidance would divide by zero, its numerator exceeds an unsigned 64-bit word, or adding the growth to the window would overflow.

### Caller must

- Provide live, accessible argument buffers with the declared extents and at least 8-byte alignment.
- Keep the complete 24-byte state view disjoint from all three inputs, code, constants and callee stack. The read-only inputs may overlap.
- Use one pre-ACK assessment for the entire ACK batch. Set the flag when the window had spare capacity because sendable application data was unavailable or flow control blocked sending. This requires separate send-capacity evidence. Pacing, anti-amplification limits, action capacity and the 1200-byte datagram admission rule do not supply that evidence.
- Use the core ABI, supply a valid return address and serialize conflicting access to the borrowed buffers until return.
- Treat all three state fields, the inputs and their addresses as public for preparation, invocation and use of the result.

### Function does

- Return success without changing the state when `window_underused` is nonzero. This applies in both slow start and congestion avoidance.
- Compare `sent_time` and the recovery start timestamp in unsigned order. Return with the state unchanged when `sent_time` is at or before recovery start.
- Add `size` to the window when the window is below the slow start threshold.
- At or above the threshold, add `floor(1200 * size / window)` using the library's 1200-byte datagram size and unsigned integer division.
- Check arithmetic before committing the new window and preserve all state bytes on failure.
- Preserve the recovery timestamp, threshold and nonvolatile ABI state.

The ACK caller supplies a packet size zero-extended from its 16-bit sent-record
field, so the numerator always fits. A valid initialized connection has a
positive window. If a window update fails, the caller completes its already
committed ACK bookkeeping with the old window.

[RFC 9002 §7.3.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.1),
[§7.3.3](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.3),
[§7.8](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.8) and
[Appendix B.5](https://www.rfc-editor.org/rfc/rfc9002.html#name-on-packets-acknowledged)
define the reference growth rules. The caller selects newly acknowledged
in-flight packets. The transition applies the library's integer-byte policy.

### Function never

- Modify any input or access other connection fields.
- Call another function, make an OS call or retain a borrowed pointer.
- Use a hardware divide instruction.

### Limits

- At most 64 shift-and-subtract iterations. The quotient decisions depend on public arithmetic operands.
- Stack of its own is 8 bytes on x86-64 including its return address, and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol is `quic_cc_acked`, local to the linked core.
- Convention is the core ABI per ARCHITECTURE.md section 6.
- Argument order is `cc`, `sent_time`, `size`, `window_underused`.

### Reference

- [Lean ACK transition](../../lean/Reference/QuicCCAckedRFC.lean).

### Proofs

- `equal`: The [four-argument development registration](../models/quic-cc-acked-rfc.md#registered-section-8-development-baseline) records the seven linked core profiles, their expected statements, and the linked and replay checks.

## Function `quic_cc_lost`

Applies a loss-triggered NewReno congestion event.

### Signature

```
quic_cc_lost(conn, sent_time, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | Connection record with the `C_SIZE` layout in `include/state.inc` |
| `sent_time` | input | 8-byte little-endian unsigned monotonic time in microseconds |
| `now` | input | 8-byte little-endian unsigned monotonic time in microseconds |

### Returns

- `QUIC_OK` (0) for every valid call, including the no-op path.

### Caller must

- Provide valid buffers with the declared extents and at least 8-byte alignment. The complete connection record is disjoint from the input buffers, code, constants and callee stack. The input buffers may overlap each other.
- Use the core ABI and supply a valid return address. Keep the borrowed buffers live and protect them against conflicting access until return.

### Function does

- Reads `sent_time` and `C_RECOVERY` (0x8c8). If `sent_time <= C_RECOVERY` in unsigned order, returns without modifying the connection or reading `now`.
- Otherwise reads `now` and `C_CWND` (0x8b8). Stores `now` to `C_RECOVERY` and stores the old window divided by 2, rounded down in unsigned integer bytes, to `C_SSTHRESH` (0x8c0). Stores the larger of that threshold and 2400 bytes to `C_CWND`.
- Applies the two-datagram minimum using the library's 1200-byte datagram size.
- Preserves all other connection bytes and the ABI's nonvolatile state.

[RFC 9002 §7.3.2](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.2)
requires halving the window to obtain the slow start threshold on entry to
recovery. [Appendix B.6](https://www.rfc-editor.org/rfc/rfc9002.html#name-on-new-congestion-event)
applies the minimum to the new congestion window. The earlier implementation
applied the floor to both fields. For example, a new congestion event with the
old window already at 2400 now stores threshold 1200 and window 2400. Repeated
loss across recovery epochs can reach this case. The optional immediate
retransmission in §7.3.2 is outside this helper's state transition.

### Function never

- Writes either input or accesses any other connection fields.
- Calls another function, makes an OS call or retains a borrowed pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_cc_lost`, local to the linked core.
- Convention: core ABI per ARCHITECTURE.md section 6.
- Argument order: `conn`, `sent_time`, `now`.

### Verification

Proof ID `equal` is registered for the seven linked core development runners.
See the [profile table and Expected statements](../models/quic-cc-lost.md#registered-section-8-development-baseline)
for build identity, premises and replay evidence.

## Function `quic_persistent_congestion`

Applies the persistent-congestion transition from RFC 9002 §§5.2, 7.6 and
Appendix B.8 to a loss batch with a caller-computed span.

### Signature

```
quic_persistent_congestion(conn, span) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | Connection record with the `C_SIZE` layout in `include/state.inc` |
| `span` | input | 8-byte little-endian unsigned duration in microseconds |

### Returns

- `QUIC_OK` (0) for every valid call.

### Caller must

- Provide valid, 8-byte-aligned buffers of the declared extents. The connection
  buffer is disjoint from the input, executable code and callee stack. Keep both
  buffers live and protected against conflicting access until return.
- Use the core ABI and supply a valid return address.
- Provide the largest send-time difference between two newly lost ack-eliciting
  packets whose send times are both strictly after the first RTT sample, with
  no acknowledged packet sent strictly between them. Consider packets in all
  packet number spaces, including acknowledged ACK-only packets. Pass zero if
  there is no positive qualifying difference or no RTT sample. This summary
  uses the RTT sample time at the loss-batch boundary.

### Function does

- Computes `3 * (C_RTT_SMOOTH + max(4 * C_RTT_VAR, 1000) + C_P_ACK_DELAY)`
  in integer microseconds for the comparison, including values outside the
  64-bit range.
- If the caller's span strictly exceeds this duration, sets `C_CWND` to 2400,
  clears `C_RECOVERY`, and replaces `C_RTT_MIN` with `C_RTT_LATEST`. Otherwise
  leaves the record unchanged. Preserves every other connection byte.
- Preserves the ABI's nonvolatile state.

### Function never

- Writes the input or accesses connection fields besides those named above.
- Calls another function, makes an OS call or retains a borrowed pointer.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on
  ARM64 and RISC-V. No allocations.

### ABI

- Role: L0.
- Symbol: `quic_persistent_congestion`, local to the linked core.
- Convention: core ABI per ARCHITECTURE.md section 6.
- Argument order: `conn`, `span`.

### Reference

[Lean reference](../../lean/Reference/QuicPersistentCongestion.lean) for
[RFC 9002 §7.6](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.6),
[Appendix B.8](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-B.8), and
[§5.2](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.2).

### Proofs

- [`equal` for all seven targets](../formal/quic-persistent-congestion.md), with the qualifying send-time span supplied by the loss detector.

## Function `quic_set_loss_timer`

Sets the loss detection timer. [RFC 9002 §6.2 and Appendix A.8](https://datatracker.ietf.org/doc/html/rfc9002#appendix-A.8)

### Signature

```
quic_set_loss_timer(conn, now) -> status
```

### Caller must

- Pass an aligned, accessible connection record and a separate aligned,
  readable 8-byte little-endian monotonic timestamp in microseconds.
- Hold exclusive write permission for the connection's loss timer and keep its
  recovery fields and the timestamp stable and readable through return.
- Provide an ABI-aligned private stack, disjoint from both buffers and code.
- Treat recovery fields and the invocation context as public. Keep secrets out
  of those fields and keep preparation, invocation timing and result handling
  independent of secrets.

### Function does

- Return `QUIC_OK` and store the earliest armed packet-space loss time in
  the connection's loss timer.
- When no loss time is armed, cancel the timer for an unvalidated server
  whose amplification credit cannot accommodate one admitted datagram.
  Compare `3 × received_bytes` against `transmitted_bytes + 1200` without
  wrapping either side.
- If no space has a loss time and the connection is earlier than closing,
  select the earliest probe deadline of a space with ack-eliciting packets in
  flight. The Application space participates only once the handshake is
  confirmed.
- With no ack-eliciting packets in flight, arm an anti-deadlock probe for a
  client only before handshake confirmation and before its first accepted
  Handshake ACK. Compute the deadline from the supplied timestamp using the
  Initial/Handshake PTO duration. The expiry handler selects Handshake when
  usable Handshake keys exist.
- Leave the timer unset when no loss or probe deadline qualifies.
- Represent an unset time by the greatest unsigned 64-bit word and saturate
  armed deadlines at the preceding timestamp.

### Function never

- Writes any byte of the connection outside the loss timer.
- Writes the timestamp, retains either buffer, or makes an OS call.

### Limits

- Allow 64 bytes below entry RSP plus the incoming eight-byte return slot
  on x86-64, 80 bytes on ARM64 and 64 bytes on RISC-V, including callees.

### ABI

- Role: L0.
- Symbol: `quic_set_loss_timer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).

### Proofs

- The [RFC 9002 reference](../../lean/Reference/QuicSetLossTimerRFC9002.lean)
  defines the uncapped duration and scheduler. The
  [arithmetic proof](../../lean/Proofs/QuicSetLossTimerAmplification.lean)
  shows that comparing the widened words implements the credit test.
- The [`equal` contract](../../lean/Expected/QuicSetLossTimerRFCBaseline.lean)
  covers [ARM64](../../lean/Expected/QuicSetLossTimerRFCARM64Baseline.lean),
  [x86-64](../../lean/Expected/QuicSetLossTimerRFCX86_64Baseline.lean) and
  [RV64GC](../../lean/Expected/QuicSetLossTimerRFCRISCV64Baseline.lean).
  See the [entry assumptions and verification scope](../formal/quic-set-loss-timer.md).

## Function `quic_on_loss_timer`

Handles expiry of the loss detection timer under [RFC 9002 section 6.2.4](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.4)
and [Appendix A.9](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.9).

### Signature

```
quic_on_loss_timer(state, connection) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Portable node arena with a live connection, packet history and sent ring |
| `connection` | input | One little-endian u64 offset into the arena |

### Returns

- Status zero after processing the expiry and updating the timer.

### Caller must

- Pass eight-byte-aligned buffers with stable extents. Provide exclusive access to the node state, separate from the input word, code and private stack.
- Select a live, aligned connection in the connection table. Dispatch a due timer with a finite current time. Keep the ring, history and retirement resources valid as required by [loss detection](#function-quic_detect_loss), [ring trimming](#function-quic_ring_tidy) and [CRYPTO retransmission](#function-quic_crypto_unacked).
- Keep timer inputs, time, packet bookkeeping, ring geometry and the public fields of these children available for tracing. Protect packet contents, keys, temporary stack data and volatile registers.

### Function does

- Select the earliest finite loss time, breaking ties in Initial, Handshake, Application order. Run loss detection in that space and trim the retired prefix of the sent ring.
- Otherwise select the earliest eligible probe. Application probes require confirmation. If no space is eligible, use Handshake when transmit keys exist and have not been discarded, or Initial otherwise.
- Mark the selected probe due. For Initial and Handshake, rewind the CRYPTO send offset to the first outstanding byte. Increment the PTO count without wrapping the maximum u64 value to zero.
- Run [timer selection](#function-quic_set_loss_timer) on the updated state in either case.

### Function never

- Makes an OS call or retains the connection argument.

### Limits

- The function uses 128 bytes of its own stack on x86-64 including the return address, 128 on ARM64 and 144 on RISC-V.
- Reserve 704 bytes on x86-64, 752 on ARM64 and 848 on RISC-V including nested calls.

### ABI

- Role: L0.
- Symbol: `quic_on_loss_timer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `connection`.

### Reference

The [expiry reference](../../lean/Reference/QuicOnLossTimer.lean) uses the
uncapped period calculation. The [selection proof](../../lean/Proofs/QuicOnLossTimerSelection.lean)
relates the scan to the earliest eligible space and the mathematical
deadline. The [vectors](../../tests/verification/quic_on_loss_timer_vectors.c)
compare the entire arena on both paths.

### Proofs

The [`equal` contract](../../lean/Expected/QuicOnLossTimerMachine.lean)
covers [ARM64](../../lean/Expected/QuicOnLossTimerARM64Machine.lean),
[x86-64](../../lean/Expected/QuicOnLossTimerX86Machine.lean) and
[RV64GC](../../lean/Expected/QuicOnLossTimerRISCV64Machine.lean).
See the [entry requirements, work bounds and disclosure](../formal/quic-on-loss-timer.md).

## Function `quic_crypto_unacked`

Finds the first unacknowledged CRYPTO offset for a PTO probe.

### Signature

```
quic_crypto_unacked(state, request, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | QUIC state with the connection and its sent ring |
| `request` | input | Two little-endian u64 words containing the state-relative live connection offset and packet number space |
| `result` | output | Little-endian u64 CRYPTO offset |

### Returns

- Zero for every valid entry.

### Caller must

- Provide aligned, accessible input buffers and an aligned, writable eight-byte result disjoint from the inputs, code and callee stack.
- Select packet number space 0, 1 or 2 and an in-bounds live connection.
- Provide a sent ring with count at most capacity. For a nonempty ring, the head is below capacity and the whole ring occupies an aligned readable state span. Each live matching record has at most six frame references.
- Keep the inputs stable for the duration of the call.

### Function does

- Takes the minimum of the current `SP_CTX_SENT` and the low 48 bits of each CRYPTO frame reference in a live record of the selected space.
- Scans exactly the occupied ring span from the head, wrapping at capacity. It leaves the result at `SP_CTX_SENT` when the ring contains no live matching CRYPTO reference.

### Function never

- Reads packet numbers, timestamps, CRYPTO payloads, connection keys or secrets.
- Makes an OS call or calls another function.

### Effects

- Reads state and request bytes and writes the result once.

### Limits

- Visits at most the sent count records and six frame references per visited record.
- Uses 16 stack bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `quic_crypto_unacked`.
- Core ABI under the pinned architecture standard, section 6.
- Argument order is `state`, `request`, `result`.

### Reference

- [Quic.CryptoUnacked.firstUnacked](../../lean/Reference/QuicCryptoUnacked.lean) follows [RFC 9002 section 6.2.4](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.4) and [Appendix A.1](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.1) for sent packet spaces and probe retransmission. The CRYPTO send cursor and packed record representation come from [the QUIC state layout](../../include/state.inc).

### Proofs

- `equal` establishes fetched-execution equality to the reference with the specified ABI, memory frame, bounded work and public access trace. The expected statements cover [ARM64](../../lean/Expected/QuicCryptoUnackedARM64Baseline.lean) and [x86-64](../../lean/Expected/QuicCryptoUnackedX86_64Baseline.lean) on Linux, macOS and Windows and [RV64](../../lean/Expected/QuicCryptoUnackedRISCV64Baseline.lean) on Linux. The [linked evidence](../formal/quic-crypto-unacked.md) records the artifact identities and replay commands.

## Test vectors

- Scenarios
  - File: [tests/runner/runner.c](../../tests/runner/runner.c): loss and key_update_loss drop datagrams.

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_recv_pn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_range_insert`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_range_remove`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ring_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_record_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_history_reserve`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_record_sent`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_record_gone`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ring_tidy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_drop_space_records`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ref_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ref_lost`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ref_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_ack`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_rtt_sample`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_detect_loss`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cc_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cc_lost`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_persistent_congestion`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_set_loss_timer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_loss_timer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_crypto_unacked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |
