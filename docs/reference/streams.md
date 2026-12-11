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

Starts a stream slot.

### Signature

```
quic_stream_new(id, local) -> stream
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64: the stream ID, or NONE until MAX_STREAMS allows one |
| `local` | input | u64: 1 when we open it |

### Function does

- Links the stream first in the list of the connection.
- Returns 0 when no slot is free.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_new`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `id`, `local`.

## Function `quic_stream_free`

Frees a stream.

### Signature

```
quic_stream_free(stream)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |

### Function does

- Frees its chunks and segments, unlinks it from its connection, and frees the slot.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_free`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `stream`.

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
- Treat the query, visited indices, compared IDs, table offset, buffer addresses and load coordinates as public. Keep other state bytes out of the invocation's disclosure and scheduling policy.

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

- Role is L0. The symbol `quic_stream_find` is local to its object.
- Section 6 core ABI. Pointer registers are `rdi, rsi, rdx, rcx` on x86-64, `x0–x3` on ARM64 and `a0–a3` on RISC-V. Status returns in `rax`, `x0` or `a0`.
- Both call sites in `quic_peer_stream` borrow the projected head and pass separate stack words for query and output. The caller converts a match offset to a transient pointer and maps the sentinel to a null pointer.

### Reference

The [Lean reference](../../lean/Reference/QuicStreamFind.lean) uses head-to-tail slot order from the requirements and the layout in `include/state.inc` at asm-quic `35110e52b78ecfe089486bb20cb53c03b159aa6b`. Connection-owned stream list layout and lookup are local requirements.

### Validation

The reference fixtures passed all 35,904 queries on Lean 4.29.1. The same expected words passed against the Linux x86-64, ARM64 and RISC-V runners and the macOS ARM64 runner. The fixtures exercise empty lists, hits throughout a sparse chain, misses, large slot indices, the all-ones ID, and output and state canaries.

The linked images were built from `c591fbfce4374fafb104c038be41f6720666699b`. The artifact audit identified exactly two incoming direct calls in `quic_peer_stream` and zero callees on each target. The [linked image definitions](../../lean/Expected/QuicStreamFindImages.lean) include the exact leaf bytes, RV64 fetch padding and incoming call encodings.

| Profile | Runner SHA-256 | Leaf bytes |
|---|---|---:|
| linux-arm64 | `31a4d23754d1af8b8e6ca7dd0d7eaab770ac5bb3c7519bd1a728441c475200a5` | 64 |
| linux-riscv64 | `4c2966c2e70c67c3aec3fe3fe4862e75a116d93ec10432db0e965e07cea5f68a` | 52 |
| linux-x86_64 | `eea134ea04f4a76e21bd4001cc4825fd557befe14f38d47adc7b8a805a1f0ca4` | 51 |
| macos-arm64 | `095f3e4b3508ccc3aa6e4603fe478411ce4ee14aa3e95150c4288e7b4b90ac3b` | 64 |
| macos-x86_64 | `24a48c9fc9058f867286ebc8a1e933e3df611c5e01314a2029e1ff6afed3c6e4` | 51 |
| windows-arm64 | `fdfda40d1cf2dfee1bb3a17280599488d3c6ae4b10617b444510443c77de45e4` | 64 |
| windows-x86_64 | `ec7e88a7c73c3888a1003be1c79250b26da991d95956fc6ed9d8f975601498ca` | 51 |

The [reference proofs](../../lean/Proofs/QuicStreamFindReference.lean) establish the decreasing rank, first-match result and slot word bounds. The [path bounds](../../lean/Proofs/QuicStreamFindBounds.lean) establish the reference schedule's retirement bound and the [linked branch checks](../../lean/Proofs/QuicStreamFindLinkedCalls.lean) check the recorded branch and direct call encodings. The [x86-64 sequence proof](../../lean/Proofs/QuicStreamFindX86Loop.lean) uses pinned x86lean semantics to establish reference output, memory update, status, stack return and saved general-purpose registers. The [fetch proof](../../lean/Proofs/QuicStreamFindX86Fetch.lean) connects those steps to the loaded bytes. The x86-64 sequence theorem also establishes the exact retired instruction and word access sequences and the retirement bound. The [ARM64 sequence proof](../../lean/Proofs/QuicStreamFindARM64Loop.lean) establishes the reference output, memory update, status and stack return under the pinned ARM64 model, whose [decoder proof](../../lean/Proofs/QuicStreamFindARM64Steps.lean) checks all sixteen linked instructions. The [ARM64 fetch proof](../../lean/Proofs/QuicStreamFindARM64Fetch.lean) connects the execution to the loaded bytes and establishes the exact retired instruction and word access sequences and the retirement bound. The shared path bounds establish that the expected word addresses fit the declared regions. The [RV64 execution proof](../../lean/Proofs/QuicStreamFindRISCV64Loop.lean) uses the pinned Sail fetch and execution model to establish the exact retired instruction sequence, reference output, status, return and ordinary RAM update. The [RV64 decoder proof](../../lean/Proofs/QuicStreamFindRISCV64Decode.lean) checks all sixteen linked instructions. Section 8 `equal` is pending for all profiles.

The independent reference archive is `trusted/stream-find-reference-952c4d3/source.tar` (SHA-256 `7ee216e557b10cdbbbc290e70a1c6136f513f8be9d54092a5d6110fcd290ba6d`). The candidate-free image and reference closure is `trusted/stream-find-images-096ba65/source.tar` (SHA-256 `0d0256591f7e473d1225927d20cd21bc9061b63b1ed0bbcd7ee5878d20717423`). The linked audit is `integration/quic-stream-find-linked-c591fbf.json` (SHA-256 `905c02d6ff50b6629916383646eaa9e2224d73c48f25d51aa0c92ca5a67b6b81`). The Lean fixture log is `quic-stream-find-agent/reference-vectors-c591fbf.log` (SHA-256 `07e2e9a06dc9930554315ab8dac1689770c21497cd86fee438484c83d85d60e6`). The fresh replay for the initial x86-64 and ARM64 sequence and RV64 decode proofs is `quic-stream-find-agent/sealed-replay-a61f8491.log` (SHA-256 `f120f279cfba2bb188b3851b56cf9b9a8cf91cb0b0c43c325a19d6aabdb75586`). These paths are relative to the remote validation directory `~/asm-quic-fv-01a25fb2`.

## Function `quic_assign_ids`

Gives IDs to our waiting streams.

### Signature

```
quic_assign_ids()
```

### Function does

- Gives IDs while the MAX_STREAMS of the peer allows: 4n for a client, 4n + 1 for a server.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_assign_ids`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.

## Function `quic_on_open_stream`

Opens a stream for the application.

### Signature

```
quic_on_open_stream(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`OpenStreamEvent`](node.md#type-openstreamevent) |

### Function does

- Opens a stream of ours; its ID comes when MAX_STREAMS allows.
- Adds STREAM_OPENED with handle 0 when no slot is free or the connection is not up.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_open_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `event`.

## Function `quic_on_stream_write`

Queues bytes on a stream.

### Signature

```
quic_on_stream_write(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`StreamWriteEvent`](node.md#type-streamwriteevent) |

### Function does

- Adds the bytes to the send queue as one chunk.
- Resets the stream with code 0 when its queue would pass `stream_queue` or the heap cannot hold the chunk.
- Ignores a stream the application closed or reset.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_stream_write`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `event`.

## Function `quic_on_stream_close`

Ends the bytes of a stream.

### Signature

```
quic_on_stream_close(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`StreamCloseEvent`](node.md#type-streamcloseevent) |

### Function does

- A FIN follows the queue.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_stream_close`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `event`.

## Function `quic_on_stream_reset`

Resets a stream for the application.

### Signature

```
quic_on_stream_reset(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`StreamResetEvent`](node.md#type-streamresetevent) |

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_stream_reset`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `event`.

## Function `quic_stream_reset_local`

Resets a stream both ways.

### Signature

```
quic_stream_reset_local(stream, code)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |
| `code` | input | u64: the application error code |

### Function does

- Sends RESET_STREAM and STOP_SENDING with the code.
- Drops the queue.
- Stops taking the data of the peer.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_reset_local`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `stream`, `code`.

## Function `quic_stream_drop`

Frees the send queue of a stream.

### Signature

```
quic_stream_drop()
```

### Function does

- Frees its segments too when its receive side is over.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_drop`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the stream in x20, rbp, s2.

## Function `quic_stream_drop_rx`

Frees the received segments of a stream.

### Signature

```
quic_stream_drop_rx()
```

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_drop_rx`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the stream in x20, rbp, s2.

## Function `quic_stream_acked`

Handles an acknowledged STREAM frame.

### Signature

```
quic_stream_acked(stream, offset, len, fin)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |
| `offset` | input | u64 |
| `len` | input | u64 |
| `fin` | input | u64: 1 with the FIN |

### Function does

- Adds the range to the acknowledged ranges.
- Moves the acknowledged offset over every range that touches it, and frees the chunks below it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_acked`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `stream`, `offset`, `len`, `fin`.

## Function `quic_stream_advance`

Moves the acknowledged offset of a stream.

### Signature

```
quic_stream_advance()
```

### Function does

- Moves it over the acknowledged ranges that touch it.
- Frees the chunks wholly below it.
- Marks the stream when its data and FIN are all acknowledged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_advance`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the stream in x20, rbp, s2.

## Function `quic_stream_lost`

Handles a lost STREAM frame.

### Signature

```
quic_stream_lost(stream, offset, len, fin)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |
| `offset` | input | u64 |
| `len` | input | u64 |
| `fin` | input | u64: 1 with the FIN |

### Function does

- Adds the part not yet acknowledged to the lost ranges.
- Sends a lost FIN again.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_lost`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `stream`, `offset`, `len`, `fin`.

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

Adds a range to a stream range list.

### Signature

```
quic_ranges_add(stream, start, end, list, max)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |
| `start` | input | u64 |
| `end` | input | u64 |
| `list` | state | a u8 count, other bits kept, then `max` pairs at list + 8 |
| `max` | input | u64 |

### Function does

- Keeps the ranges in order and joined.
- Joins the range to the last one, gap included, when the list is full.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_ranges_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `stream`, `start`, `end`, `list`, `max`.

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

- Role is L0.
- Symbol is `quic_ranges_remove`, local to the core.
- Convention is the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is the list pointer followed by the selection pointer.

### Reference

- [Stream range deletion](../../lean/Reference/QuicRangesRemove.lean).
- [Linked verification and runtime evidence](../formal/quic-ranges-remove.md).

## Function `quic_peer_stream`

Finds the stream of a frame of the peer.

### Signature

```
quic_peer_stream(id) -> (stream, error)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 |

### Function does

- Opens a new stream the peer may open, with every lower one of its kind (RFC 9000 section 3.2).
- Returns the stream, or 0 when the frame is to be ignored, and 0 or the error code.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_peer_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `id`.

## Function `quic_rx_limits`

Checks the flow control of the stream and the connection, and the final size rules, for data up to end (RFC 9000 sections 4.1 and 4.5).

### Signature

```
quic_rx_limits(stream, end) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |
| `end` | input | u64 |

### Function does

- Raises the highest offsets seen.
- Returns 0, or the error code to close the connection with.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_rx_limits`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `stream`, `end`.

## Function `quic_on_stream_frame`

Handles a STREAM frame.

### Signature

```
quic_on_stream_frame(id, offset, data, len, fin) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 |
| `offset` | input | u64 |
| `data` | input | `len` bytes |
| `len` | input | u64 |
| `fin` | input | u64: 1 with the FIN |

### Function does

- Adds the bytes past those delivered to the segments of the stream, in order, overlaps cut.
- Returns 0, or the error code to close the connection with.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_stream_frame`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `id`, `offset`, `data`, `len`, `fin`.

## Function `quic_segment_add`

Stores received bytes.

### Signature

```
quic_segment_add(stream, offset, data, len) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |
| `offset` | input | u64 |
| `data` | input | `len` bytes |
| `len` | input | u64 |

### Function does

- Puts the bytes not held yet into new segments in order.
- Returns 0, or INTERNAL_ERROR when the heap has no room.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_segment_add`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `stream`, `offset`, `data`, `len`.

## Function `quic_on_reset_stream`

Handles a RESET_STREAM frame.

### Signature

```
quic_on_reset_stream(id, code, final) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 |
| `code` | input | u64 |
| `final` | input | u64: the final size |

### Function does

- Checks and counts the final size.
- Frees the segments.
- The application hears STREAM_RESET with the code.
- Returns 0, or the error code to close the connection with.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_reset_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `id`, `code`, `final`.

## Function `quic_on_stop_sending`

Handles a STOP_SENDING frame.

### Signature

```
quic_on_stop_sending(id, code) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 |
| `code` | input | u64 |

### Function does

- Sends RESET_STREAM (RFC 9000 section 3.5).
- The application hears STREAM_RESET with the code.
- Returns 0, or the error code to close the connection with.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_stop_sending`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `id`, `code`.

## Function `quic_on_max_stream_data`

Handles a MAX_STREAM_DATA frame.

### Signature

```
quic_on_max_stream_data(id, max) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | u64 |
| `max` | input | u64 |

### Function does

- Raises the send limit of the stream.
- Returns 0, or the error code to close the connection with.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_max_stream_data`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `id`, `max`.

## Function `quic_stream_tell`

Tells the application what happened on a stream.

### Signature

```
quic_stream_tell(stream) -> freed
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | a stream slot |

### Function does

- Adds STREAM_OPENED, STREAM_DATA of the bytes in order, STREAM_FIN, STREAM_RESET, and STREAM_ACKED with the bytes acknowledged since the last one, while the action room allows.
- Gives new flow control credit.
- Returns 1 when the stream is over and freed, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_tell`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `stream`.

## Function `quic_stream_credit`

Gives new flow control credit.

### Signature

```
quic_stream_credit()
```

### Function does

- Asks for MAX_STREAM_DATA when half the window of the stream is used.
- Asks for MAX_DATA when half that of the connection is used.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_credit`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1; the stream in x20, rbp, s2.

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
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_assign_ids`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_open_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_stream_write`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_stream_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_stream_reset`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_reset_local`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_drop`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_drop_rx`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_advance`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_lost`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_reset_acked`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_ranges_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_ranges_remove`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_peer_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_rx_limits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_stream_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_segment_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_reset_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_stop_sending`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_on_max_stream_data`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_tell`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_stream_credit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |
