# Streams

Streams and flow control.

## Contents

### Functions

- [`quic_stream_new`](#function-quic_stream_new): starts a stream slot.
- [`quic_stream_free`](#function-quic_stream_free): frees a stream.
- [`quic_stream_find`](#function-quic_stream_find): finds a stream of the connection by ID.
- [`quic_assign_ids`](#function-quic_assign_ids): gives IDs to our waiting streams.
- [`quic_on_open_stream`](#function-quic_on_open_stream): opens a stream for the application.
- [`quic_on_stream_write`](#function-quic_on_stream_write): queues bytes on a stream.
- [`quic_on_stream_close`](#function-quic_on_stream_close): ends the bytes of a stream.
- [`quic_on_stream_reset`](#function-quic_on_stream_reset): resets a stream for the application.
- [`quic_stream_reset_local`](#function-quic_stream_reset_local): resets a stream both ways.
- [`quic_stream_drop`](#function-quic_stream_drop): frees the send queue of a stream.
- [`quic_stream_drop_rx`](#function-quic_stream_drop_rx): frees the received segments of a stream.
- [`quic_stream_acked`](#function-quic_stream_acked): handles an acknowledged STREAM frame.
- [`quic_stream_advance`](#function-quic_stream_advance): moves the acknowledged offset of a stream.
- [`quic_stream_lost`](#function-quic_stream_lost): handles a lost STREAM frame.
- [`quic_stream_reset_acked`](#function-quic_stream_reset_acked): ends our side of a reset stream.
- [`quic_ranges_add`](#function-quic_ranges_add): adds a range to a stream range list.
- [`quic_ranges_remove`](#function-quic_ranges_remove): removes a range from a stream range list.
- [`quic_peer_stream`](#function-quic_peer_stream): finds the stream of a frame of the peer.
- [`quic_rx_limits`](#function-quic_rx_limits): checks flow control and final size for received data.
- [`quic_on_stream_frame`](#function-quic_on_stream_frame): handles a STREAM frame.
- [`quic_segment_add`](#function-quic_segment_add): stores received bytes.
- [`quic_on_reset_stream`](#function-quic_on_reset_stream): handles a RESET_STREAM frame.
- [`quic_on_stop_sending`](#function-quic_on_stop_sending): handles a STOP_SENDING frame.
- [`quic_on_max_stream_data`](#function-quic_on_max_stream_data): handles a MAX_STREAM_DATA frame.
- [`quic_stream_tell`](#function-quic_stream_tell): tells the application what happened on a stream.
- [`quic_stream_credit`](#function-quic_stream_credit): gives new flow control credit.

## Spec

- Document: [RFC 9000](https://www.rfc-editor.org/rfc/rfc9000).
- Section: 2 (streams), 3 (stream states), 4 (flow control).

## Function `quic_stream_new`

Starts a bidirectional stream and links it at the head of its connection.

### Signature

```
quic_stream_new(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Aligned QUIC state containing the connection and stream tables |
| `request` | input | Three aligned little-endian u64 words, 24 bytes in total |

The request holds the state-relative connection slot offset at byte 0,
the initial stream ID at byte 8 and the application tag at byte 16.
For a local open, the ID is `NONE` until `quic_assign_ids` assigns it.
For a peer open, the ID is the peer's bidirectional stream ID and the tag
is zero. The caller checks the stream count limit advertised to the peer and
opens any required intervening IDs in order under RFC 9000 section 3.2.

### Returns

- `QUIC_OK` after creating the stream.
- `QUIC_BUFFER_TOO_SMALL` when the table has no free slot, including a zero-slot table. The entire state stays unchanged.

### Caller must

- Supply exclusive access to a valid state with disjoint connection and stream tables, an occupied connection, and a separate read-only request.
- Supply a finite, duplicate-free list of live streams belonging to that connection. A peer ID must be new and permitted by the connection's role and current limits.
- Keep code, input buffers and the stack mapped and protected throughout the call.

The caller treats the addresses, table geometry, used bits, owner index and
local versus peer choice as public. The only public result is the status.
The tag, other ID bits, generations, limits and remaining state may be
secret. The caller protects the state, request and retired stack, and
controls invocation timing and disclosure of stream data.

### Function does

- Takes the first free slot with [the slot allocator](node.md#function-quic_alloc_slot). It increments the generation modulo 2³², sets the used word and clears stale fields.
- Records the connection index and generation, ID, tag, previous head and opening flags. The receive final size starts at `NONE`.
- Sets receive credit from the configured stream limit. Initial send credit uses the peer's remote-stream limit for local opens and its local-stream limit for peer opens.
- Installs the new stream index as the connection's head. All other slots remain unchanged.

### Function never

- Makes an OS call or publishes a native address in the state.
- Uses the application tag or the old slot generation to select a branch or a memory address.

### Limits

- Scans at most the configured number of stream slots.
- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64 and 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_new`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`. Both arguments are pointers.

### Reference

- [Stream creation](../../lean/Reference/QuicStreamNew.lean) specifies slot selection, initialization, publication and the unchanged state on exhaustion.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-stream-new.md)

## Function `quic_stream_free`

Releases a live stream and removes it from its connection's list.

### Signature

```
quic_stream_free(state, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | The complete writable [node state](node.md), with its initialized slot tables and heap |
| `offset` | input | One aligned little-endian u64 byte offset from the state base to the stream slot |

### Returns

- `QUIC_OK` after releasing the stream.

### Caller must

- Provide an exclusive, eight-byte aligned arena with independently accessible extent covering the state. Keep the input word separate from state and the entire nested stack.
- Identify a live stream in the initialized stream table. Its connection index selects a live connection. That connection's list contains the stream exactly once, uses valid live indices and ends in `NONE`.
- Supply two finite, disjoint chains of owned allocations for the send queue and received segments. End each chain with zero and maintain the [heap invariants](node.md#function-quic_heap_free). No other owner may retain the released storage.
- Treat table layout, slot indices, list order, chain offsets and allocator metadata as public. Protect payload bytes and unrelated fields.

### Function does

- Detach each send chunk from the head and release it. Then detach and release each receive segment in order.
- Replace the connection head or the predecessor's next index with the stream's successor.
- Clear the stream's 32-bit used field. Preserve its generation. The remaining stale fields in this free slot carry no ownership.

### Function never

- Release storage twice, change the order of surviving streams, or modify a different connection.
- Modify the input word, make an OS call or retain a pointer.

### Limits

- Stack of its own including the x86-64 return address is 128 bytes on x86-64 and ARM64 and 144 bytes on RISC-V. Reserve additional stack for the lookup and heap callees.
- The [direct vectors](../../tests/verification/quic_conn_free_vectors.c) cover head, interior and tail removal, empty chains, mixed send and receive chains, and remaining-list cleanup.

### ABI

- Role: L0.
- Symbol: `quic_stream_free`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `offset`. Both arguments are pointers.

### Reference

- [Stream release](../../lean/Reference/QuicStreamFree.lean) defines queue ownership, ordered removal and the resulting directory.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-stream-free.md)

## Function `quic_stream_find`

Finds the first stream with the supplied ID in the connection's stream list.

### Signature

```
quic_stream_find(state, head, id, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Well-formed QUIC state at its base address |
| `head` | input | Aligned little-endian u64 projection of the connection's `C_STREAM_HEAD` |
| `id` | input | Aligned little-endian u64 query |
| `offset` | output | Aligned little-endian u64 state-relative byte offset or `NONE` (all ones) |

### Caller must

- Supply a state extent independently of its header. The stream table starts at the `ST_STREAM_OFF` word's value and holds `ST_STREAM_COUNT` slots of 352 bytes each, up to 1,048,576 slots. The table extent must fit before the heap within the accessible state. The entire state range must fit without address wrap.
- Pass the `C_STREAM_HEAD` word of a live connection in that state. Each reachable index must name a live stream of that connection and generation, and its `S_NEXT` must name the next such stream or be `NONE`. No index may repeat.
- Supply eight accessible bytes for each word argument. Keep the output disjoint from state, input words, code and the callee stack. Keep the inputs stable until return and grant exclusive access to the output for the call.
- Treat the query, logical list order, stream indices and IDs, table offset, buffer addresses and load coordinates as public. Keep other state bytes out of invocation scheduling. The architectural trace discloses the visited prefix and whether it ends in a hit. The result discloses the first matching stream offset or the miss sentinel.

### Function does

- Return status zero and write the offset of the first matching slot, computed as `ST_STREAM_OFF + 352 * index`. Write `NONE` on a miss. An `S_ID` of `NONE` compares as a normal u64, including when the query is `NONE`.
- Read the table offset, head and query once each. Read each visited `S_ID`, and read the slot's `S_NEXT` only on mismatch. Write the output once.
- Traverse a list suffix that decreases by one slot on each mismatch. With `n` live list entries, the modeled instruction bound is `9*n + 10`.

### Function never

- Modifies state or reads output bytes.
- Calls another function or the OS, allocates storage or retains a buffer after return.

### Limits

- Stack use is 8 bytes on x86-64 for the return address, and 0 bytes on ARM64 and RISC-V.
- Fixed output capacity is 8 bytes. No scratch buffer is used.

### ABI

- Role: L0. The symbol `quic_stream_find` is local to its object.
- Section 6 core ABI. Pointer registers are `rdi, rsi, rdx, rcx` on x86-64, `x0–x3` on ARM64 and `a0–a3` on RISC-V. Status returns in `rax`, `x0` or `a0`.
- The call in `quic_peer_stream` borrows the projected head and the ID word of the request. It places the result in a separate stack word. On a miss the caller checks the opening limits.

### Reference

The [Lean reference](../../lean/Reference/QuicStreamFind.lean) uses head-to-tail slot order from the requirements and the layout in `include/state.inc` at asm-quic `35110e52b78ecfe089486bb20cb53c03b159aa6b`. Connection-owned stream list layout and lookup are local requirements.

### Proofs

| Proof ID | Target profiles | Expected statements | Theorems |
|---|---|---|---|
| `equal` | Linux, Windows and macOS x86-64 | [x86-64](../../lean/Expected/QuicStreamFindX86.lean) | [`Quic.StreamFind.X86_64.linux_equal`, `windows_equal`, `macos_equal`](../../lean/Proofs/QuicStreamFindX86Equal.lean) |
| `equal` | Linux, Windows and macOS ARM64 | [ARM64](../../lean/Expected/QuicStreamFindARM64.lean) | [`Quic.StreamFind.ARM64.linux_equal`, `windows_equal`, `macos_equal`](../../lean/Proofs/QuicStreamFindARM64Equal.lean) |
| `equal` | Linux RV64GC | [RISC-V](../../lean/Expected/QuicStreamFindRISCV64.lean) | [`Quic.StreamFind.RISCV64.linux_equal`](../../lean/Proofs/QuicStreamFindRISCV64Equal.lean) |

The [common statement](../../lean/Expected/QuicStreamFindContract.lean) compares complete executions with the reference and specifies the output, frame, memory accesses, retirement bound and modeled timing. Its timing claim uses fixed public execution history and the platform's value-independent cost contract for the reached instruction and ordinary RAM access classes. The caller supplies the documented public data classification, extents and ownership. The loader supplies the sealed callable image, slide, permissions and continuation. The Linux RV64 environment supplies ordinary translated RAM, stable code and inputs, and physical output separation across mapping synonyms. The baseline concerns the leaf once entered. The inbound audit checks the enclosing code's direct targets and output-load continuation encodings.

### Validation

The reference fixtures passed all 35,904 queries on Lean 4.29.1. The same expected words passed against the Linux x86-64, ARM64 and RISC-V runners and the macOS ARM64 runner. The fixtures exercise empty lists, hits throughout a sparse chain, misses, large slot indices, the all-ones ID, and output and state canaries.

The table below records the original validation at `c591fbfce4374fafb104c038be41f6720666699b`. The current caller uses one lookup and takes a newly allocated stream directly from the updated head. The [linked image definitions](../../lean/Expected/QuicStreamFindImages.lean) include the exact leaf bytes, RV64 fetch padding and incoming call encodings.

| Profile | Runner SHA-256 | Leaf bytes |
|---|---|---:|
| linux-arm64 | `31a4d23754d1af8b8e6ca7dd0d7eaab770ac5bb3c7519bd1a728441c475200a5` | 64 |
| linux-riscv64 | `4c2966c2e70c67c3aec3fe3fe4862e75a116d93ec10432db0e965e07cea5f68a` | 52 |
| linux-x86_64 | `eea134ea04f4a76e21bd4001cc4825fd557befe14f38d47adc7b8a805a1f0ca4` | 51 |
| macos-arm64 | `095f3e4b3508ccc3aa6e4603fe478411ce4ee14aa3e95150c4288e7b4b90ac3b` | 64 |
| macos-x86_64 | `24a48c9fc9058f867286ebc8a1e933e3df611c5e01314a2029e1ff6afed3c6e4` | 51 |
| windows-arm64 | `fdfda40d1cf2dfee1bb3a17280599488d3c6ae4b10617b444510443c77de45e4` | 64 |
| windows-x86_64 | `ec7e88a7c73c3888a1003be1c79250b26da991d95956fc6ed9d8f975601498ca` | 51 |

The [list proof](../../lean/Proofs/QuicStreamFindReference.lean) establishes the decreasing rank and first-match result. The [footprint proof](../../lean/Proofs/QuicStreamFindContract.lean) bounds instruction fetches and data accesses. The [linked branch checks](../../lean/Proofs/QuicStreamFindLinkedCalls.lean) decode the direct call and branch destinations. Each ISA proof uses the [pinned instruction models](../models/isa.md) and checks every retired instruction, the input and output accesses, status, the eight-byte update, the preserved register state, and the return to the supplied continuation.

The following archives and replay logs are relative to the remote validation directory `~/asm-quic-fv-01a25fb2`. Each equality replay checked the theorem against the independent expected closure in Lean 4.29.1, found only `propext`, `Classical.choice` and `Quot.sound`, and passed fresh kernel replay. Validation ran manually on the approved host.

| Receipt | Path | SHA-256 |
|---|---|---|
| Frozen reference | `trusted/stream-find-reference-952c4d3/source.tar` | `7ee216e557b10cdbbbc290e70a1c6136f513f8be9d54092a5d6110fcd290ba6d` |
| Linked call and image audit | `integration/quic-stream-find-linked-c591fbf.json` | `905c02d6ff50b6629916383646eaa9e2224d73c48f25d51aa0c92ca5a67b6b81` |
| Runner manifest | `trusted/artifacts-c591fbf/runners.json` | `0fb3827de69e116ee557cda3cc3660f0a2eeac3e34103f43e0cc3cb30266af9f` |
| Lean reference fixture | `quic-stream-find-agent/reference-vectors-c591fbf.log` | `07e2e9a06dc9930554315ab8dac1689770c21497cd86fee438484c83d85d60e6` |
| x86-64 expected closure | `trusted/stream-find-x86-equal-29fed11/source.tar` | `2cd42db4d40a81008a49633d13b274f2bda5e9d99b1e12458b7b3434de79b921` |
| x86-64 equality replay | `quic-stream-find-agent/sealed-x86-equal-64bbe2ba.log` | `0e1e0b760106876572ddc1b00fa849726286899a26e1c3f6e820acde72451d72` |
| ARM64 expected closure | `trusted/stream-find-arm-equal-10548af/source.tar` | `188188e49d74e0648ba94f61906cbbea977c2a355e15fd86cde667327b86aa8b` |
| ARM64 equality replay | `quic-stream-find-agent/sealed-arm-equal-aac0a793.log` | `ef64fd5b8e013ba28fd3a5cf5d15826a98b8a963ff8357020a075ae51e10638f` |
| RV64 expected closure | `trusted/stream-find-rv-equal-c51c38d/source.tar` | `e0a382d1f9b2076a2eeebd8389c8bb3f6debd32df2552e33b49972ead4b4c920` |
| RV64 equality replay | `quic-stream-find-agent/sealed-rv-equal-d6b8eb04.log` | `7f6223812cf1d236d47be7dd48741aca31c2dc457ca9ef017497cdf4f450865f` |

## Function `quic_assign_ids`

Assigns bidirectional stream IDs as peer credit permits.

### Signature

```
quic_assign_ids(state, connection_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | [State](node.md#type-state), layout version 1 |
| `connection_offset` | Input | Aligned LE u64 offset of a connection slot from the state base |

### Returns

- `QUIC_OK` on completion, including when no streams can receive IDs.

### Caller must

- Supply a well-formed state and its independently established accessible extent. The size header must equal that extent.
- Supply the offset of a live connection slot with client or server role.
- Supply a finite, acyclic list of distinct live stream slots belonging to that connection. Links run from newest to oldest and use `NONE` to terminate. Every `NONE` ID marks a locally initiated bidirectional stream waiting for credit.
- Supply a cumulative local-open count at most the peer's bidirectional MAX_STREAMS limit. The limit is at most `2^60`. Assigned IDs are valid, and previously assigned local IDs have ordinals below the cumulative count.
- Keep the complete state buffer disjoint from code, the extent of the offset word and callee stack. Borrow the state exclusively through return and keep the offset word stable.
- Treat state geometry, connection role, credit, list topology and ID availability as public for call preparation and timing.

### Function does

- Assigns available IDs to the oldest waiting streams first.
- Assigns `4n` for a client and `4n + 1` for a server, where `n` is the cumulative local-open count before each assignment.
- Increments the cumulative count once per assignment and leaves every existing ID alone.

### Function never

- Changes any byte outside newly assigned ID words and the cumulative local-open count.
- Makes an OS call or publishes an action.

### Limits

- Stack usage is 8 bytes on x86-64 including the return address, and zero on ARM64 and RISC-V.
- For a list of length `n`, executes at most `16 + (n + 1) * (12 * n + 20)` instructions.

### ABI

- Role: L0.
- Symbol is `quic_assign_ids`, local to the linked core.
- Uses the core ABI on all targets.
- Argument order is `state`, `connection_offset`.

### Reference

- [Lean reference](../../lean/Reference/QuicAssignIDs.lean), based on RFC 9000 sections 2.1, 4.6 and 19.11 and the pinned [ETHLIB frame validity rule](https://github.com/bitminetech/ETHLIB/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Frame.lean).

### Proofs

The `equal` statements cover Linux, Windows and macOS on
[ARM64](../../lean/Expected/QuicAssignIDsARM64Baseline.lean) and
[x86-64](../../lean/Expected/QuicAssignIDsX86_64Baseline.lean), and Linux on
[RV64](../../lean/Expected/QuicAssignIDsRISCV64Baseline.lean).

## Function `quic_on_open_stream`

Requests a locally initiated bidirectional stream for the application.

### Signature

```
quic_on_open_stream(event, state, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | Input | A checked 32-byte [OpenStreamEvent](node.md#type-openstreamevent) |
| `state` | State | Initialized state arena containing the connection and stream tables |
| `actions` | State | Initialized action ByteList |

### Returns

- `QUIC_OK` after creating a stream or appending a failure notification.
- `QUIC_BUFFER_TOO_SMALL` when a failure notification is required and fewer than 40 action bytes remain. Both state buffers stay unchanged.

### Caller must

- Supply three disjoint, eight-byte aligned buffers with independently established accessible extents. Keep them separate from the code and the complete call stack.
- Supply valid connection and stream tables. For a matching active connection, preserve the ownership and list invariants of [stream creation](#function-quic_stream_new) and the opening history and credit invariants of [ID assignment](#function-quic_assign_ids).
- Supply a [valid action list](node.md#function-quic_action) with offset 24 and an eight-byte aligned byte count. The event dispatcher reserves room for the failure notification and later required actions before consuming the event.
- Protect the tag and all private state. Handle validity, active status, table occupancy, list order, pending-ID positions, role, opening counts, limit and action capacity determine the control path and addresses.

### Function does

- Resolve the event's connection handle. For an active connection with a free slot, open a pending stream with the event tag. Assign available IDs to pending local streams in opening order up to the peer's limit. The action list is unchanged.
- For a stale or unknown handle, an inactive connection or a full table, leave the arena unchanged. Append a 40-byte `STREAM_OPENED` action with handle zero, the event connection handle and the original tag if there is room.
- Leave successful changes provisional until the enclosing step publishes its results.

### Function never

- Modify the event, submit a queued action, perform an OS operation or use the application tag to choose an address or branch.

### Verification

- [`equal` statements, assumptions and disclosure](../formal/quic-on-open-stream.md)

### Limits

- The handler itself uses 96 bytes on x86-64 including the return address, 144 bytes on ARM64 and 160 bytes on RISC-V. Reserve additional stack for the deepest callee path.
- The [direct vectors](../../tests/verification/quic_on_open_stream_vectors.c) cover both roles, pending and assigned streams, exhausted tables, stale handles and the action-capacity boundary.

### ABI

- Role: L0.
- Symbol: `quic_on_open_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `event`, `state`, `actions`. All three arguments are pointers.

## Function `quic_on_stream_write`

Queues bytes on a stream.

### Signature

```
quic_on_stream_write(event, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [StreamWriteEvent](node.md#type-streamwriteevent) |
| `state` | state | Aligned node state with an independently verified extent |

### Returns

- Every permitted call returns `QUIC_OK`. The stream state records the outcome.

### Caller must

- Pass a checked event with its full payload. Borrow the state exclusively, keep the event stable and provide independent bounds and 8-byte alignment for both buffers. Keep them disjoint from one another, code and private stack.
- Establish the table layout required by `quic_stream` and a valid buddy heap. The handle can be stale or out of range.
- For a live stream, provide disjoint finite send and receive chains of distinct owned allocations as required by `quic_stream_reset_local`. The send tail identifies the last chunk or is zero for an empty queue. The queue base cannot exceed the written offset, which is below 2^62.

### Function does

- Ignore an unknown stream, a pending FIN, a reset stream or a zero-length write.
- Reset the stream with code 0 if the new offset would exceed 2^62 − 1 (RFC 9000 section 19.8), the queue would pass `stream_queue` or the heap cannot hold the chunk.
- Otherwise allocate a chunk with a 16-byte header, copy the bytes and append the chunk. On an empty queue set the head and record the previous written offset as the queue base. Update the tail and advance the written offset by the payload length.

### Function never

- Modify the event, retain a pointer into it or make an OS call.

### Effects

- The buffer addresses and extents, handle lookup, FIN and reset decisions, offsets, lengths, queue limit, queue topology and allocator topology are public. The payload bytes remain private.

### Verification

- [`equal` statements, assumptions and disclosure](../formal/quic-on-stream-write.md)

### Limits

- Own stack use is 80 bytes on x86-64 including the return address, 96 bytes on ARM64 and 112 bytes on RV64. Allow additional stack for the largest nested call path.
- A successful write copies exactly `count` bytes. A reset releases at most one block per 64 bytes of heap capacity.

### ABI

- Role: L0.
- Symbol: `quic_on_stream_write`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `event`, `state`. Both arguments are pointers.

## Function `quic_on_stream_close`

Requests a FIN after the bytes already queued on a live stream.

### Signature

```
quic_on_stream_close(event, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [StreamCloseEvent](node.md#type-streamcloseevent) |
| `state` | state | Aligned node state with an independently verified extent |

### Returns

- Status zero for each call, including repeated closes and stale handles.

### Caller must

- Pass the checked 24-byte event and the independently bounded, well-formed node state. Keep both buffers aligned to 8 bytes and disjoint from one another, code and the private stack.
- Keep the event stable and grant exclusive access to the state through return. Establish the stream table layout required by [stream lookup](node.md#function-quic_stream).
- Treat the addresses, handle and lookup projection as public. The previous flags and queued bytes remain private. Keep caller timing and use of the result independent of private data.

### Function does

- Pass the handle at byte 16 and a private output word to `quic_stream`.
- On a live handle, set bit 4 of the slot's flags word at byte 48. Preserve all other bits and the queued data. Leave state unchanged on a lookup miss.

### Function never

- Makes an OS call, retains a loan or sends a packet.

### Limits

- Own stack of 32 bytes per ISA, including the x86-64 return address. Including nested calls the bounds are 56 bytes on x86-64, 64 on ARM64 and 48 on RV64.
- Including nested calls the instruction bounds are 41 on x86-64, 48 on ARM64 and 51 on RV64.

### ABI

- Role: L0. Local symbol `quic_on_stream_close`.
- Pass the event pointer followed by the state pointer. Return the unsigned status in the core ABI integer return register.

### Reference

- [Local FIN request](../../lean/Reference/QuicStreamClose.lean) and [slot layout](../../include/state.inc). The transition follows RFC 9000 section 3.1. The event and flags representation are internal.

### Proofs

The [`equal` proof](../formal/quic-on-stream-close.md) covers the lookup,
the conditional flag update and the return to the event dispatcher.

## Function `quic_on_stream_reset`

Resets a stream for the application.

### Signature

```
quic_on_stream_reset(event, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | Input | A validated 32-byte [StreamResetEvent](node.md#type-streamresetevent) |
| `state` | State | Aligned state arena with an independently accessible extent covering `ST_SIZE` bytes |

### Returns

- Every permitted call returns `QUIC_OK`.

### Caller must

- Borrow the state exclusively and provide disjoint inputs with independent accessible extents and section 6 alignment.
- Provide a valid buddy heap. Each affected stream owns two finite, disjoint, zero-terminated chains of distinct allocated blocks for queued sends and received segments.
- Provide the stream table required by `quic_stream`. The event handle may be stale or out of range.

### Function does

- Look up the stream handle at event offset 16 and leave the state unchanged when it does not identify a live stream.
- For a live stream, pass its state-relative offset and the code at event offset 24 to `quic_stream_reset_local`.

### Function never

- Write to the inputs, release unrelated blocks, release a block twice, or issue OS actions.

### Effects

- The allocator may coalesce free buddies. The stream retains every allocation outside the chains being discarded.
- Public data include buffer addresses, extents, stream identity, queue topology, allocator topology and the control flags used to decide which queues to discard. Payloads and the value of any application error code do not determine the execution trace.

### Limits

- Own stack use is 32 bytes on x86-64 including the entry return slot, 48 bytes on ARM64 and 32 bytes on RV64. Reserve additional space for the larger of the two nested call paths.
- Each release removes one owned allocation. Both chains together have at most one block per 64 bytes of heap capacity.

### ABI

- Role: L0.
- The symbol `quic_on_stream_reset` is local to its object.
- Arguments follow signature order and the core ABI of section 6.

### Reference

The [Lean reference](../../lean/Reference/QuicOnStreamReset.lean) combines handle resolution with the local reset transition.

### Proofs

The [`equal` proofs](../formal/quic-on-stream-reset.md) cover stale and live handles, the conditional reset, allocation ownership and the return to the event dispatcher.

## Function `quic_stream_reset_local`

Records a local stream reset.

### Signature

```
quic_stream_reset_local(state, stream_offset, code) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Aligned state arena with an independently accessible extent covering `ST_SIZE` bytes |
| `stream_offset` | Input | Aligned little-endian 8-byte state-relative offset of a live stream slot |
| `code` | Input | Aligned little-endian 8-byte application error code |

### Returns

- Every permitted call returns `QUIC_OK`.

### Caller must

- Borrow the state exclusively and provide disjoint inputs with independent accessible extents and section 6 alignment.
- Provide a valid buddy heap. Each affected stream owns two finite, disjoint, zero-terminated chains of distinct allocated blocks for queued sends and received segments.
- Provide the live slot in the stream table before the heap.

### Function does

- Store the supplied code in `S_APP_CODE`. If the stream is already reset, return immediately.
- Set `SF_RESET`, `SF_RESET_SEND` and `SF_TOLD_RESET`. If the receive side was open, set `SF_STOP_SEND` and `SF_RX_DONE`.
- Clear pending reset and FIN notifications, then call `quic_stream_drop` to discard both queues.

### Function never

- Write to the inputs, release unrelated blocks, release a block twice, or issue OS actions.

### Effects

- The allocator may coalesce free buddies. The stream retains every allocation outside the chains being discarded.
- Public data include buffer addresses, extents, stream identity, queue topology, allocator topology and the control flags used to decide which queues to discard. Payloads and the value of any application error code do not determine the execution trace.

### Limits

- Own stack use is 16 bytes on all three ISAs, including the entry return slot on x86-64. Reserve additional space for `quic_stream_drop` and its callees.
- Each release removes one owned allocation. Both chains together have at most one block per 64 bytes of heap capacity.

### ABI

- Role: L0.
- The symbol `quic_stream_reset_local` is local to its object.
- Arguments follow signature order and the core ABI of section 6.

### Proofs

The `equal` statements cover first and repeated resets, including the conditional cleanup call. See the [reference](../../lean/Reference/QuicStreamResetLocal.lean) and the expected statements for [ARM64](../../lean/Expected/QuicStreamResetLocalARM64Complete.lean), [x86-64](../../lean/Expected/QuicStreamResetLocalX86Complete.lean) and [RV64](../../lean/Expected/QuicStreamResetLocalRISCV64Complete.lean).

## Function `quic_stream_drop`

Frees the send queue and, when receive processing has finished, the receive queue. See the [formal contract](../formal/quic-stream-drop.md).

### Signature

```
quic_stream_drop(state, stream_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Aligned state arena with an independently accessible extent covering `ST_SIZE` bytes |
| `stream_offset` | Input | Aligned little-endian 8-byte state-relative offset of a live stream slot |

### Returns

- Every permitted call returns `QUIC_OK`.

### Caller must

- Borrow the state exclusively and provide disjoint inputs with independent accessible extents and section 6 alignment.
- Provide a valid buddy heap. Each affected stream owns two finite, disjoint, zero-terminated chains of distinct allocated blocks for queued sends and received segments.
- Provide the live slot in the stream table before the heap.

### Function does

- Read each `Q_NEXT`, advance `S_Q_HEAD`, and return the detached allocation to the heap in chain order.
- Clear `S_Q_TAIL` and `S_NLOST` even for an empty send queue.
- If `SF_RX_DONE` is set, release the receive queue through `quic_stream_drop_rx`. Otherwise preserve its head, links and contents.

### Function never

- Write to the inputs, release unrelated blocks, release a block twice, or issue OS actions.

### Effects

- The allocator may coalesce free buddies. The stream retains every allocation outside the chains being discarded.
- Public data include buffer addresses, extents, stream identity, queue topology, allocator topology and the control flags used to decide which queues to discard. Payloads and the value of any application error code do not determine the execution trace.

### Limits

- Own stack use is 32 bytes on x86-64 including the entry return slot, 48 bytes on ARM64 and 32 bytes on RV64. Reserve space for the nested receive cleanup and heap release calls.
- Each release removes one owned allocation. Both chains together have at most one block per 64 bytes of heap capacity.

### ABI

- Role: L0.
- The symbol `quic_stream_drop` is local to its object.
- Arguments follow signature order and the core ABI of section 6.

### Proofs

The `equal` statements cover both queues, including the conditional receive cleanup and every allocator call. See the [reference](../../lean/Reference/QuicStreamDrop.lean) and the expected statements for [ARM64](../../lean/Expected/QuicStreamDropARM64Complete.lean), [x86-64](../../lean/Expected/QuicStreamDropX86Complete.lean) and [RV64](../../lean/Expected/QuicStreamDropRISCV64Complete.lean).

## Function `quic_stream_drop_rx`

Frees the received segments of a stream.

### Signature

```
quic_stream_drop_rx(state, stream_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Aligned state arena with an independently accessible extent covering `ST_SIZE` bytes |
| `stream_offset` | Input | Aligned little-endian 8-byte state-relative offset of a live stream slot |

### Returns

- `QUIC_OK` for every permitted call.

### Caller must

- Borrow the state arena exclusively. Its accessible extent, the stream offset word, code and stack obey the separation rules of section 6.
- Provide the live stream slot in the stream table before the heap.
- Provide a valid buddy heap and a finite, zero-terminated chain of distinct allocated receive segments, each owned exclusively by the stream.

### Function does

- For each segment in chain order, load its `R_NEXT`, advance `S_RX_HEAD`, and release the detached allocation via `quic_heap_free`.
- Finish with a zero receive head. An initially empty chain leaves the entire state unchanged.
- Preserve the input, unrelated state and allocated data, subject to the allocator metadata writes required for returning each detached block to the heap.
- Return without issuing OS actions. Stream flags, receive offsets, flow control, and reset notifications belong to the caller.

### Function never

- Release an allocation outside the receive chain or release a segment twice.
- Write to the input offset, change unrelated stream fields or issue an OS action.

### Effects

- Each detached segment transfers from the stream to the arena allocator. The allocator may coalesce free buddies.
- The receive data discard follows [RFC 9000 §§3.2 and 19.4](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.2).

### Limits

- Own stack use is 32 bytes on x86-64 including the entry return slot, 48 bytes on ARM64, and 32 bytes on RV64. The x86-64 callee return slot uses eight additional bytes.
- Each iteration releases one segment, with at most one segment per 64 bytes of heap capacity.

### ABI

- Role: L0.
- The symbol `quic_stream_drop_rx` is local to its object.
- Argument order follows the signature and uses the core ABI of section 6.

### Reference

- [Receive segment release relation](../../lean/Reference/QuicStreamDropRx.lean).

### Proofs

The `equal` statements cover the entire chain and every nested call to
`quic_heap_free`. [ARM64](../../lean/Expected/QuicStreamDropRxARM64.lean) ·
[x86-64](../../lean/Expected/QuicStreamDropRxX86.lean) ·
[RV64](../../lean/Expected/QuicStreamDropRxRISCV64.lean) ·
[Proof notes](../formal/quic-stream-drop-rx.md)

## Function `quic_stream_acked`

Apply an acknowledgment of a sent STREAM frame.

### Signature

```
quic_stream_acked(state, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Aligned state arena with independent accessible extent covering `ST_SIZE` |
| `request` | Input | Four aligned little-endian u64 words, 32 bytes in total |

The request holds a state-relative stream slot offset at byte 0, the first
acknowledged byte offset at byte 8, the byte count at byte 16 and the FIN
indicator (0 or 1) at byte 24.

### Returns

Every permitted call returns `QUIC_OK`.

### Caller must

- Supply disjoint buffers and exclusive ownership of the arena. Meet the live stream, heap and send queue conditions of [stream advance](#function-quic_stream_advance).
- Ensure the acknowledged start plus length fits in a u64.
- Supply sorted, coalesced intervals, with at most four loss intervals and six ACK intervals. Each pending ACK interval starts strictly above the current contiguous frontier.

### Function does

- Ignore the ACK if the send side has already been reset.
- Record the FIN acknowledgment separately from the byte interval.
- Merge overlapping and adjacent ACK intervals. Move the acknowledged offset over contiguous acknowledged bytes and free the fully covered chunks.
- Retain the earliest six pending intervals. If a seventh remains, schedule the latest one for retransmission through the loss list. Keep its FIN acknowledgment.

### Function never

- Advance the acknowledged offset across an unacknowledged byte.
- Make an OS call.

### Effects

- Only the ACK, loss, FIN and send queue fields and the corresponding heap state may change. The request remains unchanged.
- The request, reset bit, active loss intervals and the public inputs of [stream advance](#function-quic_stream_advance) are public. Payloads, keys and unrelated flags remain private.

### Limits

- The function's own stack frame is 80 bytes on x86-64 including the return address, 96 bytes on ARM64 and 112 bytes on RV64.
- Including child calls, reserve 216 stack bytes on x86-64, 224 on ARM64 and 256 on RV64. The instruction bound is 2,048 plus 2,448 per input queue chunk.
- At most two direct calls to `quic_ranges_add`, one call to `quic_stream_advance` and one call to `quic_stream_lost`.

### ABI

- Role: L0.
- Symbol: `quic_stream_acked`, local to its object.
- Arguments follow signature order under the core ABI in section 6.

### Reference

- The [byte-level reference](../../lean/Reference/QuicStreamAcked.lean) implements the [exact interval policy](../../lean/Reference/QuicStreamAcknowledged.lean).

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-stream-acked.md)

## Function `quic_stream_advance`

Advance the contiguous acknowledged prefix and retire the send allocations it covers.

### Signature

```
quic_stream_advance(state, stream_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Aligned state arena with an independently accessible extent covering `ST_SIZE` bytes |
| `stream_offset` | Input | Aligned little-endian 8-byte state-relative offset of a live stream slot |

### Returns

Every permitted call returns `QUIC_OK`.

### Caller must

- Provide disjoint buffers and exclusive state ownership under section 6.
- Supply a valid buddy heap and a live stream slot in the stream table before that heap.
- Supply at most six exact ACK intervals in sorted order and a finite, zero-terminated send queue of distinct allocated chunks owned by this stream.
- Ensure the queue base plus the sum of the chunk lengths fits in an unsigned 64-bit word.

### Function does

- Remove each leading interval starting at or below `S_ACKED`, retaining the larger of its end and the old frontier. Preserve the seven metadata bytes in the range header.
- Advance `S_Q_BASE` and `S_Q_HEAD` and free each completely acknowledged chunk in order. Clear `S_Q_TAIL` on removing the last chunk.
- Set `SF_FIN_ACKED` if bit 63 of `S_NACKS` records a FIN acknowledgment and the frontier has reached `S_WRITTEN`.

### Function never

- Cross a gap in the acknowledged prefix, release a partially acknowledged chunk, or make an OS call.

### Effects

- Only the stream's ACK list, frontier, send queue, FIN flag and associated allocator state may change in the arena. The borrowed input remains unchanged.
- The public execution inputs are the buffer and code locations, arena extent, slot offset, queue offsets and sizes, queue base, written and acknowledged positions, active ACK intervals, FIN acknowledgment bit and heap topology including free-list order. Payload, keys and unrelated flags are private.

### Limits

- The local frame uses 40 bytes on x86-64 and 48 bytes on ARM64 and RV64. On x86-64 the caller's return slot and a nested return slot each use another eight bytes.
- At most 768 modeled instructions plus 2,448 per input chunk.
- At most six calls to `quic_ranges_remove` and one call to `quic_heap_free` per owned send allocation.

### ABI

- Role: L0.
- The symbol `quic_stream_advance` is local to its object.
- Arguments follow signature order and the core ABI of section 6.

### Reference

- [Send queue advancement](../../lean/Reference/QuicStreamAdvance.lean) applies the stream layout and contiguous ACK rule.

### Proofs

- [`equal` statements, assumptions and disclosure](../formal/quic-stream-advance.md)

## Function `quic_stream_lost`

Schedules the unacknowledged part of a STREAM range for retransmission.

### Signature

```
quic_stream_lost(stream, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | state | An aligned, writable 352-byte stream slot |
| `request` | input | An aligned, read-only 24-byte request |

The request contains three little-endian u64 words. `QSL_START` and
`QSL_END` give the inclusive start and exclusive end. `QSL_FIN` is 1
for a lost FIN and 0 otherwise. See [the layout](../../include/state.inc).

### Returns

- `QUIC_OK` on every valid call, including when no retry is needed.

### Caller must

- Supply a well-formed stream with at most four sorted, disjoint, coalesced
  lost ranges. Supply an ordered interval, possibly empty. All endpoints
  and the contiguous acknowledgement frontier are unsigned byte offsets.
- Lend the stream exclusively through return. Keep the request stable and
  separate the stream, request, caller and callee stack frames, and code.
- Treat addresses, range bounds, active lost ranges, count, the reset bit,
  contiguous acknowledgement frontier and FIN indicators as public.
  The caller controls invocation timing and subsequent use of the list.

### Function does

- Leaves a reset stream unchanged.
- Sets `SF_FIN_LOST` for a lost FIN unless bit 63 of `S_NACKS` already
  records its acknowledgement. Preserves all other flag bits.
- Clips the lower endpoint to `S_ACKED`. Inserts a nonempty remainder
  with [quic_ranges_add](#function-quic_ranges_add) at capacity four.
  A full loss list may cover gaps for retransmission. The ACK list stays
  exact. The ACK overflow caller supplies the omitted interval without FIN.

### Function never

- Changes the acknowledgement frontier, ACK ranges, or the request.
- Makes an OS call, publishes effects, or transfers ownership.

### Limits

- The ARM64 frame uses 128 bytes and the RISC-V frame uses 144 bytes.
  On x86-64 the frame includes the incoming return word and uses 128 bytes.
  The nested call brings the peak to 136 bytes.
- The stream retains at most four lost ranges. There is at most one call
  to `quic_ranges_add`.

### ABI

- Role: L0. Local symbol `quic_stream_lost` uses the core ABI in section 6.
- Pass pointers in the order `stream`, `request`. Return an unsigned
  64-bit status in the ABI integer return register.

### Reference

The [Lean reference](../../lean/Reference/QuicStreamLost.lean) uses
ETHLIB byte order and the local stream and loss-list layouts. The
[reference vectors](../../tests/verification/QuicStreamLostVectors.lean)
and [assembly vectors](../../tests/verification/quic_stream_lost_vectors.c)
exercise reset, FIN acknowledgement, clipping, merging and loss-list overflow.

### Proof claim

The `equal` claim covers the [common baseline](../../lean/Expected/QuicStreamLostBaseline.lean)
and the linked [ARM64](../../lean/Expected/QuicStreamLostARM64.lean),
[x86-64](../../lean/Expected/QuicStreamLostX86_64.lean) and
[RV64GC](../../lean/Expected/QuicStreamLostRISCV64.lean) statements.
The [proof notes](../formal/quic-stream-lost.md) describe the caller and
platform obligations, public observations and nested range insertion.

## Function `quic_stream_reset_acked`

Marks the sending half of the stream terminal when a packet carrying its
RESET_STREAM is acknowledged. [RFC 9000 §3.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.1),
[RFC 9002 §6](https://www.rfc-editor.org/rfc/rfc9002.html#section-6).

### Signature

```
quic_stream_reset_acked(flags)
```

- State `flags` is the stream slot's eight-byte `S_FLAGS` word at offset 48.
  It is an unsigned little-endian bitset, aligned to eight bytes. All initial
  bit patterns are valid.
- Returns `QUIC_OK` (0).

### Caller must

- Pass a readable and writable eight-byte flags word whose accessible extent
  is established by the stream slot allocation. Keep it live and exclusively
  borrowed during the call, disjoint from code, constants and the return slot.
- Dispatch only after recovery acknowledges a packet carrying the stream’s
  RESET_STREAM and resolves its frame reference to the live stream slot.
- Supply the core ABI entry stack and return path. Concurrent calls must
  use separate flags words or serialize access.

### Function does

- Sets `SF_FIN_ACKED` (bit 6), preserving every other bit and all memory
  outside the flags word. Repeated acknowledgements leave the bit set.

### Function never

- Calls another function, makes an OS call, retains the argument, or transfers
  ownership.

### Effects

- The caller retains ownership of the updated flags word. Entry and return
  control and accessed addresses are public. The initial flags value is
  allowed to affect the updated flags word.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes
  on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_reset_acked`, internal to the library.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `flags`.

### Reference

- [Authoritative requirements and layout](../../include/state.inc).
- [Lean reference](../../lean/Reference/QuicStreamResetAcked.lean).

### Proofs

The registered Section 8 `equal` statements cover the core leaf on each target.

| ISA | Target profiles | Expected statement |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [Quic.StreamResetAcked.X86_64](../../lean/Expected/QuicStreamResetAckedX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Quic.StreamResetAcked.ARM64](../../lean/Expected/QuicStreamResetAckedARM64Baseline.lean) |
| RV64GC | Linux | [Quic.StreamResetAcked.RISCV64](../../lean/Expected/QuicStreamResetAckedRVBaseline.lean) |

The [development verification record](../formal/quic-stream-reset-acked.md)
identifies the theorem providers, linked runners, entry premises and validation status.

## Function `quic_ranges_add`

Adds a range to a fixed-capacity stream range list.

### Signature

```
quic_ranges_add(list, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | One little-endian eight-byte header and a fixed number of 16-byte range slots |
| `request` | input | Three little-endian u64 words holding start, end and capacity |

### Returns

- `QUIC_OK` after updating the list.
- `QUIC_BUFFER_TOO_SMALL` when an acknowledged range would require a seventh separate slot.
- `QUIC_INVALID_ARGUMENT` for a reversed incoming range, unsupported capacity or count above capacity.

### Caller must

- Supply a capacity of four for lost and CRYPTO receive range lists, or six for acknowledged range lists.
- Provide all `8 + 16 * capacity` accessible list bytes for supported capacities and at least eight list bytes for an unsupported capacity.
- Supply active ranges in unsigned ascending order, with `start ≤ end` inside each range and the end strictly below the next start. A count greater than capacity is accepted for validation.
- Lend the list exclusively and keep its entire extent disjoint from the 24-byte request, executable code, constants and the callee stack. Both argument addresses are eight-byte aligned.
- For a full CRYPTO receive list, call only with a range that overlaps or touches an active range. This restriction keeps missing CRYPTO bytes out of the receive list.

### Function does

- Stores the active count in the first header byte and preserves the remaining seven header bytes.
- Merges overlapping or touching ranges and preserves the order of other active ranges.
- When a separate lost range would exceed capacity, fills the gap through the final range and coalesces the covered suffix.
- Preserves the complete list on nonzero status.
- Shifts entries stably. After merging, the old final slot supplies any vacated tail slots through the previous count. Bytes beyond the larger of the previous and resulting counts remain unchanged.

### Function never

- Fills a gap in the acknowledged list.
- Modifies the request or keeps a pointer after return.
- Invokes another function or makes an OS call.

### Limits

- Capacity four or six.
- Own stack use is zero bytes. The x86-64 return reads the caller's eight-byte continuation.

### ABI

- Role: L0.
- Symbol: `quic_ranges_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `list`, `request`.
- The list kind, endpoints, capacity, argument addresses and return context are public. Header metadata and inactive room do not control branches or memory access addresses.

### Reference

- [Quic.RangesAdd.reference](../../lean/Reference/QuicRangesAdd.lean) implements the fixed layouts from the stream and CRYPTO state and uses the pinned ETHLIB little-endian integer codec.
- The [`equal` proofs](../formal/quic-ranges-add.md) cover all seven linked targets, including exact ACK overflow rollback and loss range coalescing.

## Function `quic_ranges_remove`

Removes a range from a stream range list.

### Signature

```
quic_ranges_remove(list, selection) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `list` | state | Stream range list with an eight-byte header followed by 16-byte entries |
| `selection` | input | Two little-endian u64 words holding the index and capacity |

### Returns

- `QUIC_OK` when the active entry at the given index has been removed.
- `QUIC_INVALID_ARGUMENT` when the count exceeds capacity or the index is outside the active entries.

### Caller must

- Supply a lost or CRYPTO receive range list with capacity four, or an acknowledged range list with capacity six.
- Supply both buffers at eight-byte-aligned addresses and borrow the list exclusively for the call.
- Keep the full list and selection extents disjoint from each other, the code, constants and the callee stack.

### Function does

- Reads the count from the low byte of the list header.
- Shifts the following active entries left by one and decrements the count on success.
- Preserves the seven metadata bytes, the vacated slot, and all bytes outside the changed count and shift destinations.
- Leaves the entire list unchanged on failure.

### Function never

- Makes an OS call.

### Limits

- Stack of its own is eight bytes on x86-64 including the return address, and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol is `quic_ranges_remove`, local to the core.
- Convention is the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is the list pointer followed by the selection pointer.

### Reference

- [Stream range deletion](../../lean/Reference/QuicRangesRemove.lean).
- [Linked verification and runtime evidence](../formal/quic-ranges-remove.md).

### Proofs

The registered `equal` statements cover
[ARM64](../../lean/Expected/QuicRangesRemoveARM64Baseline.lean),
[x86-64](../../lean/Expected/QuicRangesRemoveX86Baseline.lean) and
[RV64](../../lean/Expected/QuicRangesRemoveRISCV64Baseline.lean).
The checked runner supplies the linked entry and caller bytes for each profile.

## Function `quic_peer_stream`

Resolves the bidirectional stream ID of a frame received from the peer.

### Signature

```
quic_peer_stream(state, request, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Exclusive state arena |
| `request` | input | Two little-endian u64 words holding the connection offset and stream ID |
| `outcome` | output | Two little-endian u64 words holding the transport error and stream offset |

### Caller must

- Supply disjoint 8-byte-aligned buffers, stable mappings, an ABI stack and
  a valid continuation. Keep the buffers, code and stack separate.
- Supply a live connection, an ID below 2^62 and a well-formed stream
  table with a finite acyclic list for this connection. The state has a heap
  after the table even when the table is empty. The connection
  role is 0 or 1. The bidirectional opening counts respect their limits
  and the maximum stream count is at most 2^60.
- Treat addresses, stream IDs, the list and slot occupancy, role,
  opening counters and limits as public.

### Function does

- Returns status 0 and writes both outcome words. A nonzero stream
  offset identifies a slot relative to the state base. Two zero words
  mean that the stream is over and the frame is ignored.
- Reports STREAM_LIMIT_ERROR (4) for unidirectional streams. Otherwise
  looks for a matching stream before applying opening rules.
- For an absent local ID, reports STREAM_STATE_ERROR (5) if the stream
  number has not been opened. For an absent peer ID at or above the
  advertised count, reports STREAM_LIMIT_ERROR. Ignores an absent
  stream below its side's opening count.
- Opens missing peer streams in ascending order through the requested
  number (RFC 9000 sections 2.1, 3.2 and 4.6). Each successful allocation
  advances the peer count and prepends a stream with tag zero.
  If the table fills, reports INTERNAL_ERROR (1) and preserves the
  successfully opened prefix. Every error outcome has stream offset zero.

### Function never

- Makes an OS call, retains a pointer or returns an address in the outcome.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-peer-stream.md)

### Limits

- Stack of its own is 96 bytes on x86-64 including the return address,
  128 bytes on ARM64 and 144 bytes on RISC-V. With callees the limits
  are 216, 240 and 272 bytes respectively.
- At most one list lookup, one successful allocation per missing
  stream and one failed allocation.

### ABI

- Role: L0.
- Symbol: `quic_peer_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `outcome`.

## Function `quic_rx_limits`

Checks receive credit and final size, then accounts for newly received offsets.
See the [receive-credit proof and replay instructions](../formal/quic-rx-limits.md).

### Signature

```
quic_rx_limits(stream, connection, receive, transport_error) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | state | 352-byte stream slot |
| `connection` | state | 2520-byte connection slot |
| `receive` | input | 16 bytes, with the exclusive end at offset 0 and final-size declaration flag at offset 8 |
| `transport_error` | output | 8-byte unsigned transport error, or zero |

- All request fields and the output are little-endian unsigned 64-bit words.
- A zero flag describes ordinary data. A nonzero flag declares the end as the final size.

### Returns

- Status 0 with a populated transport outcome.
- The outcome is 0 for acceptance, 3 for `FLOW_CONTROL_ERROR` or 6 for `FINAL_SIZE_ERROR`.

### Caller must

- Supply aligned, disjoint, valid buffers of the declared sizes under exclusive access for the duration of the call.
- Pass the stream and its owning connection. Use the pinned slot layout in `include/state.inc`.
- Calculate a STREAM exclusive end from its offset and length without wrapping. A RESET_STREAM supplies its final size directly.

### Function does

- Rejects an end above the QUIC maximum (2^62 - 1) with `FLOW_CONTROL_ERROR`.
- Rejects data past the known final size, conflicting final sizes, and final sizes below the highest received offset with `FINAL_SIZE_ERROR`.
- Rejects an end past the advertised stream maximum or new credit exceeding the connection maximum with `FLOW_CONTROL_ERROR`.
- Raises the stream high-water mark on acceptance and charges the connection only for the increase.
- Records the final size on acceptance of a final-size declaration.

### Function never

- Changes either slot on rejection.
- Modifies the request buffer or retains any pointer.
- Makes a nested call or an OS call.

### Limits

- Stack use is eight bytes for the x86-64 return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol is `quic_rx_limits`, local to its object.
- Uses the standard core ABI with pointers in signature order.

### Reference

- [RFC 9000 §4.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.1), [§4.5](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.5) and [§19.8](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.8).
- [Lean receive-credit and final-size reference](../../lean/Reference/QuicRxLimits.lean) with the QUIC integer width from [ETHLIB c8ebfeda63e6603abb6e4db4531f2888bc6b49ec](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean).

### Proofs

The `equal` statements cover Linux, Windows and macOS on
[ARM64](../../lean/Expected/QuicRxLimitsARM64Baseline.lean) and
[x86-64](../../lean/Expected/QuicRxLimitsX86_64Baseline.lean), and Linux on
[RV64](../../lean/Expected/QuicRxLimitsRISCV64Baseline.lean).

## Function `quic_on_stream_frame`

Applies one received STREAM frame under RFC 9000 sections 4 and 19.8.

### Signature

```
quic_on_stream_frame(state, request, data, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | live QUIC state arena |
| `request` | input | six u64 words giving connection offset, stream ID, stream offset, length, data skip and FIN |
| `data` | input | aligned backing buffer containing the frame payload |
| `outcome` | output | two u64 words giving the protocol error and selected stream offset |

### Returns

- Status zero. A nonzero protocol error in the first outcome word requests connection closure.

### Caller must

- Supply eight-byte-aligned buffers and little-endian words. Establish a readable span of skip plus length bytes independently of the data. The skip is at most seven. Neither the size nor the exclusive end may wrap.
- Use a live connection offset, a stream ID below 2^62 and FIN zero or one. Supply the slot, receive chain, flow-control and heap invariants required by [peer selection](#function-quic_peer_stream), [receive limits](#function-quic_rx_limits) and [segment insertion](#function-quic_segment_add).
- Keep state, output and stack mutually disjoint and separate from inputs and executable code.

### Function does

- Rejects an overflowing or out-of-range final offset with FLOW_CONTROL_ERROR and stream offset zero.
- Applies peer selection and publishes the selected state-relative stream offset, or zero when no stream is selected. Ignores late data for a completed receive side.
- Applies the receive limits before clipping the prefix already delivered. Stores only the missing bytes. Propagates selection, limit and insertion errors in the first outcome word.

### Function never

- Retains an argument pointer, changes input bytes or makes an OS call.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-on-stream-frame.md)

### Limits

- The frame occupies 96 bytes on x86-64, 128 bytes on ARM64 and 144 bytes on RV64. Including incoming and nested returns and the deepest callee, the respective bounds are 312, 368 and 416 bytes.

### ABI

- Role: L0.
- Symbol: `quic_on_stream_frame`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `data`, `outcome`.

## Function `quic_segment_add`

Inserts the missing intervals of a received STREAM payload in stream-offset order.

### Signature

```
quic_segment_add(state, request, data, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | live QUIC state arena |
| `request` | input | four u64 words giving stream slot offset, start, exclusive stop and data skip |
| `data` | input | backing bytes with the first payload byte at skip |
| `outcome` | output | one u64 protocol error |

### Returns

- Status zero. The outcome is zero for success and INTERNAL_ERROR (1) for heap exhaustion.

### Caller must

- Supply eight-byte-aligned buffers and little-endian words. Establish the state extent and the readable extent of `data` independently. The latter covers skip plus stop minus start bytes, including any prefix clipped by the caller. All extents and address calculations must fit without wrapping.
- Supply a live stream slot in the arena, a valid [buddy heap](node.md#function-quic_heap_alloc) and its exclusively owned receive chain. The chain is finite and acyclic with positive-length, ordered, nonoverlapping intervals. Each allocation covers its 24-byte header and all its data. The head and next links are state-relative offsets, with zero marking the end.
- Supply a range with delivered offset ≤ start ≤ stop < 2^62. Every buffered interval also lies between the delivered offset and the stream limit.
- Keep the state, output and stack mutually disjoint and separate from the inputs and code.

### Function does

- Preserves every buffered byte on overlap. For each uncovered interval in ascending order, allocates a 24-byte header plus the missing byte count, links it into the chain and copies the corresponding input bytes.
- Stops at the first failed allocation. Earlier insertions remain valid and the caller receives the protocol error. An empty range or a fully covered range needs no allocation.

### Function never

- Changes either input, retains a pointer or makes an OS call.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-segment-add.md)

### Limits

- The frame occupies 112 bytes on x86-64 including the incoming return address, 112 bytes on ARM64 and 128 bytes on RV64. The nested allocator adds eight bytes on x86-64 only.

### ABI

- Role: L0.
- Symbol: `quic_segment_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `data`, `outcome`.

## Function `quic_on_reset_stream`

Handles a decoded RESET_STREAM frame (RFC 9000 sections 4.5 and 19.4).

### Signature

```
quic_on_reset_stream(state, request, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Exclusively borrowed arena as for [peer stream lookup](#function-quic_peer_stream) |
| `request` | Input | Five little-endian u64 words holding the connection offset, stream ID, application error code, final size and final-size declaration flag (1) |
| `outcome` | Output | Two little-endian u64 words holding the transport error and state-relative stream offset |

The first two request words are the lookup input. The last two form the
[receive-credit request](#function-quic_rx_limits). The flag is an internal
ABI field. It occupies the decoder's next-offset word after the caller has
advanced the packet cursor.

### Returns

- Return status 0 for every permitted call. The first outcome word reports
  zero for acceptance or the transport error for rejection. The second
  retains the lookup offset even on a subsequent credit rejection.

### Caller must

- Supply disjoint, 8-byte-aligned buffers with independently established
  extents, a valid continuation and ABI stack, separate from the code.
- Meet the directory and role conditions of [peer stream lookup](#function-quic_peer_stream).
  The ID, application error code and final size must be below 2^62.
- Maintain receive accounting. Delivered bytes cannot exceed received
  bytes. The connection totals include the resolved stream's contribution.
  Supply the heap and receive-chain ownership for [receive release](#function-quic_stream_drop_rx).
- Treat locations, directory inputs, receive completion and credit inputs,
  receive queue offsets and allocator topology as public. The application
  error code and payload are private.

### Function does

- Publish the lookup outcome. Stop on a zero offset or a completed receive
  side, retaining any streams opened during lookup.
- Check the final size and receive limits. On rejection publish the credit
  error without changing either slot after lookup.
- On acceptance, charge the increase in the high-water mark, count the
  remaining undelivered bytes as delivered on the connection and stream,
  store the peer code, mark receive completion and schedule STREAM_RESET
  in place of STREAM_FIN. Release the receive queue in order.

### Function never

- Modify the request, retain a pointer or make an OS call.

### Effects

- Update only the arena, the outcome and temporary stack storage.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-on-reset-stream.md)

### Limits

- Own stack use is 32 bytes on x86-64 including the return address, 96 bytes
  on ARM64 and 112 bytes on RISC-V.
- Reserve space for the largest of the three nested calls including its
  callees. Each runs at most once per invocation.

### ABI

- Role: L0.
- Symbol: `quic_on_reset_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `outcome`.

## Function `quic_on_stop_sending`

Handles a decoded STOP_SENDING frame.

### Signature

```
quic_on_stop_sending(state, request, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Exclusively borrowed arena as for [peer stream lookup](#function-quic_peer_stream) |
| `request` | Input | Three little-endian u64 words holding the connection offset, stream ID and application error code |
| `outcome` | Output | Two little-endian u64 words holding the transport error and state-relative stream offset |

### Returns

- Return status 0 for every permitted call, including a protocol rejection.

### Caller must

- Supply disjoint, 8-byte-aligned buffers with independently established extents.
  Supply an ABI stack and a valid continuation. Keep code and stack separate from buffers.
- Meet the directory, opening history, role and public input conditions of
  [peer stream lookup](#function-quic_peer_stream). Both frame values must be below 2^62.
- Supply the queue and heap ownership required by [stream drop](#function-quic_stream_drop).
  Its public inputs, the reset bit and the reset notification history are public.
  The application error code and payload are private.

### Function does

- Resolve the ID with `quic_peer_stream` and publish both outcome words.
  A zero offset ends processing. Preserve any prefix opened before exhaustion.
- On the first reset, store the code for both the peer and application,
  schedule RESET_STREAM and request STREAM_RESET notification unless already
  delivered. Release queued sends and, if receive processing is complete,
  discard the receive queue as specified by [stream drop](#function-quic_stream_drop).
- Leave an already reset stream unchanged (RFC 9000 section 3.5).

### Function never

- Make an OS call, retain a buffer pointer or write to the request.

### Effects

- Update only the arena, the outcome and temporary stack storage.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-on-stop-sending.md)

### Limits

- Own stack use is 32 bytes on x86-64 including the return address, 96 bytes
  on ARM64 and 112 bytes on RISC-V.
- Reserve space for the larger of the two nested calls, including their
  callees. At most one stream drop follows the peer lookup.

### ABI

- Role: L0.
- Symbol: `quic_on_stop_sending`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `outcome`.

## Function `quic_on_max_stream_data`

Handles a decoded MAX_STREAM_DATA frame.

### Signature

```
quic_on_max_stream_data(state, request, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | State | Exclusively borrowed arena as for [peer stream lookup](#function-quic_peer_stream) |
| `request` | Input | Three little-endian u64 words holding the connection offset, stream ID and maximum stream data |
| `outcome` | Output | Two little-endian u64 words holding the transport error and state-relative stream offset |

### Returns

- Return status 0 for every permitted call, including a protocol rejection.

### Caller must

- Supply disjoint, 8-byte-aligned buffers with independently established extents.
  Supply an ABI stack and a valid continuation. Keep code and stack separate from buffers.
- Meet the directory, opening history, role and public input conditions of
  [peer stream lookup](#function-quic_peer_stream). Both frame values must be below 2^62.
- The credit value and old send limit may be private. Neither selects a branch
  or a memory address.

### Function does

- Resolve the ID with `quic_peer_stream` and publish both outcome words.
  A zero offset ends processing. Preserve any prefix opened before exhaustion.
- For a nonzero stream offset, set the send limit at slot byte 120 to the larger
  of its previous value and the advertised maximum. This includes a newly
  opened stream (RFC 9000 sections 4.1 and 19.10).

### Function never

- Make an OS call, retain a buffer pointer or write to the request.

### Effects

- Update only the arena, the outcome and temporary stack storage.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-on-max-stream-data.md)

### Limits

- Own stack use is 32 bytes on x86-64 including the return address, 96 bytes
  on ARM64 and 112 bytes on RISC-V.
- Including peer lookup and its callees the bounds are 248 bytes on x86-64,
  336 bytes on ARM64 and 384 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_max_stream_data`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `outcome`.

## Function `quic_stream_tell`

Reports stream events in order and releases a completed stream.

### Signature

```
quic_stream_tell(state, request, actions, freed) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | Input/output | Node state including the connection, stream and allocator |
| `request` | Input | Three little-endian u64 words holding the connection and stream offsets from `state`, then the number of action bytes to reserve |
| `actions` | Input/output | Action ByteList with a 24-byte header and a byte count |
| `freed` | Output | Little-endian u64 set to 1 on release and 0 otherwise |

### Caller must

- Supply aligned, disjoint objects with valid extents, separate from the active stack. The action count must be a multiple of eight and fit the list.
- Identify a live stream of the specified connection. Maintain valid slot links, counters, flow limits and allocator metadata. Receive segments must be ordered, nonempty and separately owned.
- Save the next slot index before calling if traversing the stream list. A released slot no longer belongs to the connection.

### Function does

- Returns `QUIC_OK`. Reports STREAM_OPENED before data. Defers a pending open for a peer stream without an ID.
- Delivers contiguous STREAM_DATA up to the first gap. A 40-byte record fits up to eight data bytes. Each record uses a 32-byte prefix and rounds the payload up to eight bytes. It advances both delivery counters, compacts a partial head and returns exhausted blocks to the heap.
- Reports STREAM_FIN at the final offset unless the receive side is already done. Reports a pending STREAM_RESET in place of FIN and reports newly acknowledged bytes in STREAM_ACKED.
- Stops when the next record cannot fit after the reserve. Retains the remaining events for a later call.
- Updates flow credit after processing the notifications. Releases a completed stream when both directions are done and no reset or stop remains pending. A peer release can raise MAX_STREAMS up to 2^60.

The [Lean reference](../../lean/Reference/QuicStreamTell.lean) defines the event order, action bytes and release decision.

### Function never

- Makes an OS call or appends a partial action record.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_tell`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `actions`, `freed`.

### Proofs

- The `equal` statements cover event ordering, partial delivery, release and paired traces on all seven targets. [x86-64](../../lean/Expected/QuicStreamTellX86Machine.lean) · [ARM64](../../lean/Expected/QuicStreamTellARM64Machine.lean) · [RV64](../../lean/Expected/QuicStreamTellRISCV64Machine.lean) · [Assumptions and checks](../formal/quic-stream-tell.md)

## Function `quic_stream_credit`

Gives new flow control credit.

### Signature

```
quic_stream_credit(config, connection, stream) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | Input | 192-byte `Config` |
| `connection` | State | 2520-byte connection slot |
| `stream` | State | 352-byte stream slot |

### Returns

- `QUIC_OK` on completion.

### Caller must

- Borrow each slot exclusively and provide the complete eight-byte-aligned buffers. The slot buffers must be disjoint from each other, the configuration, code, constants and callee stack.
- Provide the live connection and its stream. The delivered byte count for each scope must be at most its advertised limit, and that limit must be at most `2^62 - 1`.
- Provide the connection and stream receive windows from the configuration. Each window is less than `2^60`.
- Treat the buffer addresses, configured receive windows, receive limits, delivered byte counts, final stream size and the connection and stream flag words as public for this operation.

### Function does

- For each receive scope, replenish credit when the remaining credit is at most half the configured window. Exactly half qualifies. For odd windows, remaining credit must be at most the integer floor of half the window.
- Use the delivered byte count plus the configured window as the next limit, capped at `2^62 - 1`. Publish an update only if this increases the limit, by storing it and setting `SF_MSD` or `CF_MAX_DATA` in the corresponding slot.
- Replenish stream credit only while the receive side is open and the final size is unknown. Evaluate connection credit independently.

### Function never

- Changes bytes outside the two receive limits and their flag words.
- Emits frames, makes calls or transfers ownership.

### Limits

- Own stack use is eight bytes for the x86-64 return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0. The symbol `quic_stream_credit` is local to its object.
- Core ABI for each ISA under ARCHITECTURE.md section 6.
- Argument order is `config`, `connection`, `stream` followed by the returned status.

### Reference

- Receive-credit policy follows the function requirements and [RFC 9000 §§4.1–4.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-4.1). The [Lean reference](../../lean/Reference/QuicStreamCredit.lean) uses the QUIC integer capacity from pinned [ETHLIB](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean).

### Proofs

- `equal` on ARM64. Fetched execution matches the reference and preserves the specified frame and common ABI. See the [Linux, macOS and Windows statements](../../lean/Expected/QuicStreamCreditARM64Baseline.lean) and [linked development evidence](../formal/quic-stream-credit.md).

### Unit vectors

- The [direct cases](../../tests/verification/quic_stream_credit_vectors.tsv) cover exact half, odd windows, zero and one-byte windows, closed streams, saturation and pending flags. Expected values follow the function requirements and RFC 9000 §§4.1–4.2 and §16.

## Test vectors

- Scenarios
  - File: [tests/runner/runner.c](../../tests/runner/runner.c): handshake, reset and limits.
- Shell loop test
  - File: [tests/shell/loop.c](../../tests/shell/loop.c): a 256 KiB echo on one stream.

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_stream_new`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_assign_ids`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_open_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_stream_write`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_stream_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_stream_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_reset_local`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_drop_rx`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_advance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_lost`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_reset_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ranges_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_ranges_remove`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_peer_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_rx_limits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_stream_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_segment_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_reset_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_stop_sending`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_max_stream_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_tell`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_credit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |
