# Connections

Connection slots, IDs and closing.

## Contents

### Functions

- [`quic_conn_new`](#function-quic_conn_new): starts a connection slot.
- [`quic_conn_free`](#function-quic_conn_free): frees a connection.
- [`quic_space`](#function-quic_space): gives the byte offset of a packet number space record.
- [`quic_conn_find`](#function-quic_conn_find): finds a connection by our connection ID.
- [`quic_conn_find_odcid`](#function-quic_conn_find_odcid): finds a server connection by the first ID of its client.
- [`quic_pto_period`](#function-quic_pto_period): gives the probe timeout.
- [`quic_conn_close`](#function-quic_conn_close): closes a connection.
- [`quic_conn_drain`](#function-quic_conn_drain): drains a connection.
- [`quic_close_timer`](#function-quic_close_timer): sets the end of closing or draining.
- [`quic_discard_space`](#function-quic_discard_space): discards the keys of a packet number space.
- [`quic_confirm`](#function-quic_confirm): confirms the handshake.
- [`quic_idle_reset`](#function-quic_idle_reset): starts the idle timer again.

## Spec

- Document: [RFC 9000](https://www.rfc-editor.org/rfc/rfc9000).
- Section: 5 (connections and connection IDs) and 10 (closing).

## Function `quic_conn_new`

Starts a connection slot.

### Signature

```
quic_conn_new(state, role, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Initialized QUIC state, with validated configuration and well-formed slot table and buddy heap. |
| `role` | Input | Aligned little-endian u64, 0 for client and 1 for server. |
| `offset` | Output | Aligned little-endian u64, a byte offset from the state base. |

The buffers are disjoint. The caller supplies eight accessible bytes for each
of `role` and `offset` and the full initialized extent for `state`.

### Function does

- Acquires a slot and sets its fields to their initial values.
- Draws our connection ID from the slot index, 16 bits of the generation, and
  four bytes from the state-backed generator.
- Allocates the sent ring, initializes its packet-history descriptor to three
  zero words, then allocates and initializes the TLS block.
- Returns `QUIC_OK` and writes a nonzero slot offset on creation.
- Returns `QUIC_OK` and writes zero for the connection-limit outcome when a
  slot or heap allocation is unavailable. If a slot was acquired, releases
  that slot and its temporary ownership before publishing this outcome. The
  generation, generator counter, and bytes in free storage can change.
- Makes no OS call. The legacy cleanup path releases state-owned memory.

### Sent ring and history

The configured request holds 16 to 65536 records of 128 bytes each. A
successful allocation therefore uses a power-of-two buddy block of at least
4096 bytes. For block size `B`, the 16-byte allocator header leaves
`B - 16` bytes of payload. Since `B` is a multiple of 128, the stored
capacity is `floor((B - 16) / 128) = B / 128 - 1`. The trailer starts
immediately after those records, at `B - 128` from the start of the block,
and the remaining 112 bytes accommodate its 24 bytes. This layout preserves
the existing ring capacity and separates the descriptor from the allocator
header and every record. Initialization also covers reused blocks and happens
before a TLS allocation can fail.

### Dependencies

Slot acquisition uses `quic_alloc_slot`. Heap reservation uses
`quic_heap_alloc` and the ring capacity uses `quic_heap_room`. The connection
ID uses `quic_conn_index` and `quic_random`, with `crypto_sha256` reached
through `quic_random`. TLS initialization uses `quic_zero`. Cleanup on the
connection-limit outcome uses `quic_conn_free` to release owned blocks
through `quic_heap_free`.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_conn_new`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `role`, `offset`. All three arguments are pointers.
- Returns status `QUIC_OK` in the ABI integer return register.

## Function `quic_conn_free`

Frees a connection.

### Signature

```
quic_conn_free(state, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | QUIC state buffer |
| `offset` | input | pointer to an aligned unsigned little-endian 64-bit state-relative byte offset |

### Returns

- `QUIC_OK` after releasing the connection.

### Caller must

- Supply exclusive access to an aligned state of independently verified size and a separate read-only aligned offset word.
- Maintain a finite, duplicate-free list of live streams owned by this connection. Each stream must satisfy the [stream cleanup requirements](streams.md#function-quic_stream_free).

The offset identifies an occupied connection slot, including one partially
initialized by the constructor. The state owns each nonzero heap reference
released by the connection and its streams. If the sent ring exists, its
initialized 24-byte packet history descriptor starts at
`C_SENT + SR_SIZE * C_SENT_CAP` relative to the state. The input word is
disjoint from state and the callee's stack.

### Function does

- Releases the TLS block, the packet history allocation, the sent ring,
  and the token, followed by the packet number spaces' heap blocks and
  the connection's streams.
- Skips the history descriptor when there is no sent ring. A nonzero
  `QPH_OFFSET` owns an allocation even when `QPH_COUNT` is zero. The
  history allocation is released before the ring that holds its descriptor.
- Clears the TLS, sent-ring, token, and packet-space heap offsets, then
  clears the slot's used flag. Returns `QUIC_OK`.

The releases preserve the allocation of every unrelated block. Stream
retirement follows the current head and preserves each slot generation.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 144 bytes on RISC-V.
- Including nested calls, the writable stack below the entry stack pointer spans 256 bytes on x86-64 and ARM64 and 288 bytes on RISC-V.

### Tests

- [Cleanup vectors](../../tests/verification/quic_conn_free_vectors.c) exercise empty and populated connection slots, stream chains and constructor rollback.

### ABI

- Role: L0.
- Symbol: `quic_conn_free`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `offset`. Both arguments are pointers.
- Returns status `QUIC_OK` in the ABI integer return register.

### Reference

- [Connection release](../../lean/Reference/QuicConnFree.lean) defines the order of heap operations, stream retirement and slot updates.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-conn-free.md)

## Function `quic_space`

Gives the connection-relative byte offset of a packet number space record.

### Signature

~~~
quic_space(space, offset) -> status
~~~

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | input | u64 packet number space index |
| `offset` | output | u64 connection-relative byte offset |

### Returns

- 0 for all valid inputs.

### Caller must

- Provide separate 8-byte regions for space and offset, each aligned to 8 bytes.
- Supply space as 0 for Initial, 1 for Handshake, or 2 for Application Data.
- Add the offset to the base of a valid connection slot to obtain its record address.

### Function does

- Reads the input as little-endian and writes the little-endian offset `C_SPACES + SP_SIZE × space`.
- Preserves the input and caller memory outside the output.

### Function never

- Reads prior output contents, writes outside the output, allocates, or calls the OS.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_space`, local to its object.
- Convention: core ABI (`ARCHITECTURE.md` section 6).
- Argument order: space, offset.

### Reference

- [RFC 9002 §4.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-4.1) defines separate recovery spaces and puts 0-RTT and 1-RTT in the same space. [Appendix A.2](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.2) lists the three categories.
- [Connection layout](../../include/state.inc) assigns indices 0 through 2, with `C_SPACES` at byte 344 and `SP_SIZE` equal to 496.
- [Lean reference](../../lean/Reference/QuicSpace.lean) maps these categories to byte offsets. The pinned ETHLIB source, [c8ebfeda](https://github.com/bitminetech/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic), models packet number handling within a space. The category-to-record mapping is defined here.

### Proofs

The `equal` claim for [all seven core profiles](../formal/quic-space.md)
uses the statements for [x86-64](../../lean/Expected/QuicSpaceX86.lean),
[ARM64](../../lean/Expected/QuicSpaceARM64.lean) and
[RV64GC](../../lean/Expected/QuicSpaceRV.lean). The caller establishes
the index range, ABI, memory protection and public addresses. Only the
offset and success status are disclosed. The caller controls use of the
result and invocation timing.

## Function `quic_conn_find`

Finds a connection by our connection ID.

### Signature

```
quic_conn_find(dcid, n, node, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dcid` | input | Eight-byte-aligned buffer for the destination connection ID |
| `n` | input | Little-endian u64 containing the wire length |
| `node` | input | Node state with a well-formed connection table |
| `offset` | output | Little-endian u64 node-relative offset |

### Returns

- Status `0` for a match or a miss.

### Caller must

- Supply eight-byte-aligned bases for `dcid`, `n`, `node` and `offset`. Establish the readable node and length extents and the writable output extent independently.
- Establish eight readable bytes at `dcid` when `n` is eight. `quic_on_datagram` stages this input in a dedicated stack buffer after validating the packet extent and checking that the length is eight.
- Keep the output word disjoint from the inputs, code and return stack.
- Keep the borrowed inputs stable through the return.

### Function does

- Writes zero when the supplied length differs from eight.
- Interprets the first two bytes of an eight-byte ID as a little-endian slot index.
- Writes the node-relative offset when the index is in range, the slot is in use, every ID byte matches, and the slot state differs from `CS_DONE`.
- Writes zero on any other lookup miss.

### Function never

- Reads the wire ID for a length other than eight.
- Modifies the node state or performs an external effect.

### Limits

- Stack footprint of eight bytes on x86-64 including the return address, and zero bytes on ARM64 and RISC-V.
- At most 19 retired instructions on x86-64, 24 on ARM64 and 44 on RISC-V.

### ABI

- Role: L0.
- Internal symbol `quic_conn_find`.
- Core ABI for each ISA.
- Argument order `dcid`, `n`, `node`, `offset`.

### Reference

- [Independent Lean lookup](../../lean/Reference/QuicConnFind.lean) based on the internal slot layout at asm-quic `a2bf0899ae72a56fefe6741f53b6e987311c07b3` and [EthLib's little-endian decoder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean).

### Test vectors

- [Machine-code vectors](../../tests/verification/quic_conn_find_vectors.c) and [Lean vectors](../../tests/runner/lean/QuicConnFindVectors.lean) use the pinned node layout and checked slot conditions.
- The vectors cover every 16-bit slot index, single-byte mismatches, unused and done slots, and non-eight lengths including the maximum u64.

### Proof obligation

The registered `equal` statements cover functional results, return state,
bounded execution, the memory footprint and the declared trace for each
linked profile. The trace may disclose the argument addresses, wire length,
decoded index, table bounds, and the selected slot's in-use, ID-match and
done checks. Callers allow those disclosures when preparing the inputs,
invoking the lookup and using its result.

- x86-64 on Linux, macOS and Windows. [Expected statements](../../lean/Expected/QuicConnFindX86.lean)
- ARM64 on Linux, macOS and Windows. [Expected statements](../../lean/Expected/QuicConnFindARM64.lean)
- RV64GC on Linux. [Expected statement](../../lean/Expected/QuicConnFindRV.lean)

[Linked development evidence](../formal/quic-conn-find.md)

## Function `quic_conn_find_odcid`

Finds the first server connection whose handshake began with the original
destination connection ID on the supplied socket and address.

### Signature

```
quic_conn_find_odcid(dcid, socket, addr, node, dcid_extent, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dcid` | input | [`ConnectionId`](node.md#type-connectionid) |
| `socket` | input | u64 |
| `addr` | input | [`Address`](node.md#type-address) |
| `node` | input | Node state |
| `dcid_extent` | input (boundary) | u64 accessible byte count |
| `offset` | output | u64 node-relative byte offset |

### Returns

- `0` for a completed lookup.
- `BUFFER_TOO_SMALL` when `dcid_extent` is below 32 bytes.

### Caller must

- Supply eight-byte-aligned buffers whose accessible ranges do not wrap.
- Supply the independently established accessible byte count for `dcid`.
- Supply eight readable bytes for each scalar input and 32 readable bytes for `addr`.
- Supply the stable, readable node header and its complete connection table.
- Keep the table at the portable layout's connection offset with fewer than 65536 slots.
- Supply canonical original connection IDs for live server handshake slots, with zeroes after the logical ID.
- Supply eight writable bytes for `offset`, disjoint from inputs, code and stack.
- Allow disclosure of the lookup arguments, slot liveness, role, handshake state, and match outcomes, including the first matching slot and work required to find it.

### Function does

- Leaves the output untouched when the query extent is below 32 bytes.
- Writes zero for a query length above 20 bytes.
- Scans slots in increasing index order.
- Skips unused slots, client slots and slots outside `CS_HANDSHAKE`.
- Writes the first matching slot's node-relative offset when the original ID, socket and full address match.
- Writes zero when no slot matches, including a noncanonical query ID.

### Function never

- Reads the query on the capacity failure path.
- Changes the node or performs external effects.
- Reads cryptographic secrets or retains any borrowed buffer.

### Limits

- Eight bytes of stack on x86-64, including the return address.
- Zero bytes of stack on ARM64 and RV64GC.
- At most 46 retired instructions per available slot plus 20 for entry, exit and an empty scan.

### ABI

- Role: L0.
- Internal symbol `quic_conn_find_odcid`.
- Core ABI for each ISA.
- Argument order `dcid`, `socket`, `addr`, `node`, `dcid_extent`, `offset`.

### Reference

- [Independent Lean lookup](../../lean/Reference/QuicConnFindODCID.lean) based on the connection requirements and portable layout at asm-quic `0cedcf869202e1006d8eac5d5ea04b60e22d1aeb` and the original DCID in [RFC 9000 §7.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-7.2).

### Proof obligation

`equal` covers status, first-match output, memory safety, ABI preservation,
bounded execution and the permitted trace. See the
[linked proof](../formal/quic-conn-find-odcid.md) for the
seven profile statements and their evidence.

## Function `quic_pto_period`

Gives the probe timeout of RFC 9002 section 6.2.1.

### Signature

```
quic_pto_period(conn, space, period) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | input | version 1 connection slot, `C_SIZE` bytes |
| `space` | input | 8-byte unsigned little-endian packet-number space |
| `period` | output | 8-byte unsigned little-endian duration in microseconds |

### Returns

- `0` writes the duration.
- `2` (`QUIC_INVALID_ARGUMENT`) leaves all argument bytes unchanged. This covers an unknown space or a duration that exceeds the unsigned 64-bit range.

### Caller must

- Supply independently accessible, disjoint, 8-byte-aligned regions with the declared extents. Keep the connection and space words stable and grant exclusive access to the output for the call.
- Establish the core ABI, including the return address, stack alignment and platform memory permissions. Keep the code and selected continuation mapped and executable for the call.
- Use the public timing inputs and addresses under the documented disclosure policy when preparing, scheduling and consuming calls.
- Supply space 0 for Initial, 1 for Handshake, or 2 for Application when expecting success.

### Function does

- Adds smoothed RTT and the greater of four times RTT variance and 1,000 microseconds.
- Includes the peer's maximum ACK delay only for Application.
- Multiplies the sum by two raised to the full consecutive PTO count. Counts of 64 or greater always exceed the duration range because the base period is at least 1,000 microseconds.
- Connections can disable idle timeout or negotiate a timeout longer than 131 seconds.
- Checks representability across the full unsigned 64-bit input range. A first RTT sample can come from a difference of 64-bit timestamps, so the interface does not assume that RTT estimates fit a smaller type.
- Reads only the space word and the necessary connection fields `C_RTT_VAR`, `C_RTT_SMOOTH`, `C_P_ACK_DELAY`, and `C_PTO_COUNT`. Timing fields and packet-number space are public for the control-flow and memory-access trace.

### Function never

- Make a nested call, allocate or release a resource, start asynchronous work, or publish an action.
- Write to a borrowed input, the return slot, or code. Rejections leave all memory unchanged.

### Effects

- Stores the period on success. No other writes, calls, external effects, scratch or resource context.
- Timer callers cap an unrepresentable PTO-based deadline at `UINT64_MAX - 1`, the last finite deadline before the `NONE` sentinel.

### Limits

- With the declared buffer extents, ARM64 retires at most 29 modeled instructions. x86-64 and RISC-V retire at most 30.
- The x86-64 return slot occupies 8 bytes. ARM64 and RISC-V use a link register. The leaf reserves no extra stack space.
- The output capacity is 8 bytes and there is no scratch or retained work.

### ABI

- Role: L0.
- Symbol: `quic_pto_period`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pointer order: `conn`, `space`, `period`.

### Reference

- [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).
- [Lean reference](../../lean/Reference/QuicPTOPeriodUncapped.lean).

### Proofs

The registered proof ID is `equal`. The profiles use the library core ABI inside the indicated development runner format.

| ISA | OS and boundary | Expected Lean statements |
| --- | --- | --- |
| ARM64 | Linux ELF, macOS Mach-O, Windows PE | [`LinuxBaseline`, `MacosBaseline`, `WindowsBaseline`](../../lean/Expected/QuicPTOPeriodUncappedARM64Baseline.lean) |
| x86-64 | Linux ELF, macOS Mach-O, Windows PE | [`LinuxBaseline`, `MacosBaseline`, `WindowsBaseline`](../../lean/Expected/QuicPTOPeriodUncappedX86_64Baseline.lean) |
| RISC-V RV64GC | Linux ELF | [`LinuxBaseline`](../../lean/Expected/QuicPTOPeriodUncappedRISCV64Baseline.lean) |

The target-qualified theorem names and build evidence appear in the [development baseline record](../formal/quic-pto-period.md#registered-development-baseline).

## Function `quic_conn_close`

Queues CONNECTION_CLOSE and enters the closing period (RFC 9000 section 10.2.1).

### Signature

```
quic_conn_close(conn, now, error, reason) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | 2,520-byte connection slot |
| `now` | input | 8-byte unsigned little-endian monotonic clock snapshot in microseconds |
| `error` | input | 8-byte unsigned little-endian local QUIC error code |
| `reason` | input | 8-byte unsigned little-endian `QUIC_ERR_*` reported to the application |

### Caller must

- Supply 8-byte-aligned accessible buffers with the connection slot, the
  input words, the callee stack, and executable code disjoint.
- Own the connection slot for the duration of the call and keep the input
  words stable. Supply a core ABI stack and return address. On Linux RISC-V,
  use ordinary RAM with stable virtual memory mappings and permissions.
- Treat the argument addresses, connection lifecycle state, whether the
  stored reason is zero, timing words, clock snapshot, and call timing as public.

### Function does

- Leaves the connection unchanged if the state is closing or greater.
- Records the supplied error and records the supplied reason if the existing
  reason is zero.
- Enters closing, sets `CF_CLOSE_FRAME` and `CF_GONE`, and passes the connection
  and snapshot to `quic_close_timer`. That routine resets PTO backoff, sets the
  saturated three-PTO close deadline, and cancels the loss and ping timers.
- Returns `QUIC_OK` (0).

### Function never

- Calls the operating system, acquires or releases a resource, or borrows
  a caller buffer after returning.
- Overwrites a previously recorded nonzero reason or modifies the
  connection on an already-closing return.

### Limits

- Stack including the timer and nested PTO is at most 56 bytes on x86-64
  (including return addresses) and 48 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_conn_close`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `conn`, `now`, `error`, `reason`. There are no output buffers.

### Reference

- [Local close transition reference](../../lean/Reference/QuicConnClose.lean).

### Proofs

- The `equal` claim covers all seven targets. See the
  [registered expected statements](../formal/quic-conn-close.md#development-baseline)
  and [shared requirements](../../lean/Expected/QuicConnCloseBaseline.lean).

## Function `quic_conn_drain`

Drains a connection the peer closed or reset: it sends nothing for 3 PTO (RFC 9000 section 10.2.2).

### Signature

```
quic_conn_drain(conn, now, error) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | 2,520-byte connection slot |
| `now` | input | 8-byte unsigned little-endian monotonic clock snapshot in microseconds |
| `error` | input | 8-byte unsigned little-endian peer QUIC error code |

### Caller must

- Supply 8-byte-aligned accessible buffers with the connection slot, the
  input words, the callee stack, and executable code disjoint.
- Own the connection slot for the duration of the call and keep the input
  words stable. Supply a core ABI stack and return address. On Linux RISC-V,
  use ordinary RAM with stable virtual memory mappings and permissions.
- Treat the argument addresses, connection lifecycle state, timing words,
  clock snapshot, and call timing as public. The error and unrelated connection
  contents do not determine control flow or memory access addresses.

### Function does

- Leaves the connection unchanged if the state is draining or greater.
- Preserves the stored error when the state is closing. In an earlier state,
  records the supplied peer error.
- Enters draining, sets `CF_GONE`, clears `CF_CLOSE_FRAME`, and passes the
  connection and snapshot to the checked `quic_close_timer`. That routine
  resets PTO backoff, sets the three-PTO close deadline with saturation, and
  cancels the loss and ping timers.
- Returns `QUIC_OK` (0).

### Function never

- Makes an OS call, retains an argument, or publishes external work.
- Changes any connection word other than the state, flags, error, and the four
  timer words updated by `quic_close_timer`.

### Limits

- Stack including the timer and nested PTO is at most 56 bytes on x86-64
  (including the return addresses) and 48 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_conn_drain`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `conn`, `now`, `error`. There are no output buffers.

### Reference

- [Drain transition reference](../../lean/Reference/QuicConnDrain.lean).

### Proofs

- The [development baseline record](../formal/quic-conn-drain.md#development-baseline)
  registers `equal` for the seven linked runners. The preconditions and
  guarantees are expressed in the [linked requirements](../../lean/Expected/QuicConnDrainBaseline.lean).

## Function `quic_close_timer`

Sets the end of closing or draining.

### Signature

```
quic_close_timer(conn, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | 2,520-byte connection slot |
| `now` | input | 8-byte unsigned little-endian monotonic clock snapshot in microseconds |

### Caller must

- Supply accessible buffers aligned to 8 bytes. The writable connection slot
  must be disjoint from the clock word, executable code, and the callee's stack.
- Own the slot exclusively for this call and keep the clock word stable while it
  is borrowed. The two direct callers borrow the enclosing state's clock word.
- Supply a valid core ABI stack and return address, and keep the direct call
  bound to the checked `quic_pto_period` implementation.
- Treat the clock word, timing fields, buffer addresses, and call timing as
  public. The routine's remaining connection contents can contain secrets.
  The caller supplies the clock snapshot and controls invocation and use of
  the resulting timer values.

### Function does

- Clears PTO backoff before computing the Application Data PTO with
  [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1).
- Sets the closing or draining deadline to the clock plus three PTO durations,
  as in [RFC 9000 §10.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-10.2).
  An unrepresentable PTO or deadline maps to the last finite timestamp
  (`2^64 - 2`). The Lean reference uses unbounded arithmetic before clamping.
- Cancels the loss and ping timers with `NONE` (`2^64 - 1`) and returns
  `QUIC_OK` (0) for every admitted input.

### Function never

- Reads a hidden clock, makes an OS call, retains an argument, or publishes
  external work.
- Writes the clock word or any connection bytes outside the PTO count and the
  close, loss, and ping deadline words.

### Limits

- Total stack including the nested PTO call is at most 56 bytes on x86-64
  (both return addresses included), and 48 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_close_timer`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `conn`, `now`. There are no output buffers.

### Reference

- [Close timer reference](../../lean/Reference/QuicCloseTimer.lean).

### Proofs

- `equal` covers the checked timer and nested uncapped PTO execution for all
  seven development profiles. [Expected statements](../../lean/Expected/QuicCloseTimerBaseline.lean) and
  [profile registrations](../formal/quic-close-timer.md#section-8-development-baseline).

## Function `quic_discard_space`

Discards the keys of one packet number space.

### Signature

```
quic_discard_space(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Portable node allocation with the extent from the node header. |
| `request` | input | 16 bytes with the little-endian u64 connection offset and space (0 Initial, 1 Handshake, 2 Application). |

### Returns

- `QUIC_OK` (0).

### Caller must

- Pass a live connection in the node's connection table and keep its state-relative spans inside the supplied allocation.
- Lend exclusive access to the node. Keep the aligned input separate from the state and callee stack and readable throughout the call.
- Provide the stack and storage required by the nested calls.
- Supply a valid sent ring for `quic_drop_space_records` and valid recovery fields for `quic_set_loss_timer`.
- Provide separately owned CRYPTO send and receive allocations or zero offsets. Preserve the lifetime of all other allocations.
- Treat layout, role, selection flags and the callees' declared control decisions as public. Protect keys and payloads during preparation, invocation and use of the results.

### Function does

- Leaves the node unchanged if the space has already been discarded.
- Sets the discard flag and removes the space's packets from flight accounting without generating ACK or loss callbacks.
- Releases both CRYPTO buffers and clears their offsets, the send length, the sent count and the pending ACK count.
- Clears the scheduled ACK, loss deadline and last eliciting send time to `NONE`.
- Resets the probe count and recomputes the loss timer.

### Function never

- Makes an OS call.
- Writes the input or retains the caller's pointer.

### Effects

- The enclosing operation controls publication of changes to the node.
- Released storage returns to the node heap. The caller must discard all outstanding references to that storage.

### Limits

- Own stack use is 112 bytes on x86-64 and ARM64 and 128 bytes on RISC-V. The x86-64 figure includes the return address.

### ABI

- Role: L0.
- Symbol: `quic_discard_space`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `state`, then `request`.

### Reference

- RFC 9001 §4.9 and RFC 9002 §§6.2.2 and 6.4.
- [Lean reference](../../lean/Reference/QuicDiscardSpace.lean) and [formal contract](../formal/quic-discard-space.md).
- `equal` covers the first return and all nested calls on [ARM64](../../lean/Expected/QuicDiscardSpaceARM64.lean) and [x86-64](../../lean/Expected/QuicDiscardSpaceX86.lean) for Linux, Windows and macOS, and on [RV64](../../lean/Expected/QuicDiscardSpaceRISCV64.lean) for Linux.

## Function `quic_confirm`

Confirms a client handshake.

### Signature

```
quic_confirm(state, connection) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Portable node allocation with the extent from the node header. |
| `connection` | input | 8 bytes containing the little-endian u64 state-relative connection offset. |

### Returns

- `QUIC_OK` (0).

### Caller must

- Pass a live connection in the node's connection table and keep its state-relative spans inside the supplied allocation.
- Lend exclusive access to the node. Keep the aligned input separate from the state and callee stack and readable throughout the call.
- Provide the stack and storage required by the nested calls.
- Supply a client awaiting confirmation and an independently owned TLS block or a zero TLS offset.
- Meet the requirements of [space discard](connections.md#function-quic_discard_space) for the Handshake space when selected.
- Treat layout, role, selection flags and the callees' declared control decisions as public. Protect keys and payloads during preparation, invocation and use of the results.

### Function does

- Sets `CF_CONFIRMED` and discards the Handshake space.
- Releases the TLS block and sets its offset to zero.

### Function never

- Makes an OS call.
- Writes the input or retains the caller's pointer.

### Effects

- The enclosing operation controls publication of changes to the node.
- Released storage returns to the node heap. The caller must discard all outstanding references to that storage.

### Limits

- Own stack use is 80 bytes on x86-64, 112 bytes on ARM64 and 128 bytes on RISC-V. The x86-64 figure includes the return address.

### ABI

- Role: L0.
- Symbol: `quic_confirm`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `state`, then `connection`.

### Reference

- RFC 9001 §§4.1 and 4.9.
- [Lean reference](../../lean/Reference/QuicConfirm.lean) and [formal contract](../formal/quic-confirm.md).
- `equal` covers the first return and all nested calls on [ARM64](../../lean/Expected/QuicConfirmARM64.lean) and [x86-64](../../lean/Expected/QuicConfirmX86.lean) for Linux, Windows and macOS, and on [RV64](../../lean/Expected/QuicConfirmRISCV64.lean) for Linux.

## Function `quic_idle_reset`

Starts the idle timer again (RFC 9000 section 10.1).

### Signature

```
quic_idle_reset(conn, now, keep_alive) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | 2520-byte connection slot (`C_SIZE`) |
| `now` | input | 8-byte clock word in microseconds |
| `keep_alive` | input | 8-byte configured quiet period in milliseconds |

### Returns

- `QUIC_OK` for every valid call.

### Caller must

- Provide aligned, disjoint buffers with nonwrapping extents and exclusive ownership of the connection slot for the call.
- Provide a disjoint, writable 64-byte stack frame under the target ABI and an executable mapping for the registered code.
- Invoke the reset after accepted packet processing or the first ack-eliciting send since reception, or when initializing the timer for a new connection.
- Treat the input timer words and the connection's timeout and recovery operands as public.

### Function does

- Use the smaller nonzero advertised idle timeout, or the sole nonzero timeout when the other is zero.
- Use at least three times the current Application Data PTO when idle timeout is enabled.
- Write `NONE` to `C_IDLE_AT` when both advertised idle timeouts are zero.
- Write `NONE` to `C_PING_AT` when the keep-alive interval is zero.
- Cap an enabled absolute deadline at `NONE - 1`, preserving `NONE` as the disabled sentinel.

### Function never

- Changes connection fields other than `C_IDLE_AT` and `C_PING_AT`.
- Makes an OS call or retains a buffer.

### ABI

- Role: L0.
- Symbol: `quic_idle_reset`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: connection slot, current clock, configured keep-alive interval.

### Reference

- [`Quic.IdleReset.reference`](../../lean/Reference/QuicIdleReset.lean) uses [RFC 9000 §10.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-10.1) and the [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1) Application Data PTO. The ETHLIB snapshot at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` provides QUIC wire, packet, frame, TLS and protection references. Idle timer and PTO behavior use the local RFC references.

### Proofs

- `equal`, ARM64 Linux, macOS and Windows. [Registered statements](../../lean/Expected/QuicIdleResetARM64Baseline.lean)
- `equal`, x86-64 Linux, macOS and Windows. [Registered statements](../../lean/Expected/QuicIdleResetX86_64Baseline.lean)
- `equal`, RV64 Linux. [Registered statement](../../lean/Expected/QuicIdleResetRISCV64Baseline.lean)
- [Development proof and linked artifact evidence](../formal/quic-idle-reset.md)

## Test vectors

- Scenarios
  - File: [tests/runner/runner.c](../../tests/runner/runner.c): handshake, timeout, idle, reset, errors and limits.

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_conn_new`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_conn_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_space`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_find_odcid`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_pto_period`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_drain`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_close_timer`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_discard_space`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_confirm`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_idle_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |
