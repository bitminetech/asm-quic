# Node

The node: config, state, step, events.

## Contents

### Functions

- [`quic_state_size`](#function-quic_state_size): gives the bytes of the state of a config.
- [`quic_init`](#function-quic_init): builds a node with no connections.
- [`quic_step`](#function-quic_step): runs the node for one step.
- [`quic_layout`](#function-quic_layout): checks a config and lays out its state.
- [`quic_check_addr`](#function-quic_check_addr): checks an address.
- [`quic_check_event`](#function-quic_check_event): checks one event.
- [`quic_event`](#function-quic_event): hands an event to the function of its kind.
- [`quic_on_dial`](#function-quic_on_dial): starts a client connection.
- [`quic_on_close`](#function-quic_on_close): closes a connection for the application.
- [`quic_connections`](#function-quic_connections): runs every connection for the step.
- [`quic_conn_timers`](#function-quic_conn_timers): runs the timers of a connection.
- [`quic_conn_tell`](#function-quic_conn_tell): tells the application what happened on a connection.
- [`quic_conn_deadline`](#function-quic_conn_deadline): adds the deadlines of a connection to the wakeup.
- [`quic_copy`](#function-quic_copy): copies bytes.
- [`quic_zero`](#function-quic_zero): zeroes bytes.
- [`quic_equal`](#function-quic_equal): compares bytes in constant time.
- [`quic_heap_alloc`](#function-quic_heap_alloc): allocates a heap block.
- [`quic_heap_free`](#function-quic_heap_free): frees a heap block.
- [`quic_heap_room`](#function-quic_heap_room): gives the bytes a heap block holds.
- [`quic_random`](#function-quic_random): draws random bytes.
- [`quic_reseed`](#function-quic_reseed): mixes entropy into the random bytes generator.
- [`quic_action`](#function-quic_action): adds an action.
- [`quic_room`](#function-quic_room): gives the action bytes left.
- [`quic_wake_at`](#function-quic_wake_at): brings the wakeup forward.
- [`quic_slot`](#function-quic_slot): finds the slot of a handle.
- [`quic_conn`](#function-quic_conn): finds the connection of a handle.
- [`quic_stream`](#function-quic_stream): finds the stream of a handle.
- [`quic_handle`](#function-quic_handle): gives the handle of a slot.
- [`quic_conn_handle`](#function-quic_conn_handle): gives the handle of a connection.
- [`quic_stream_handle`](#function-quic_stream_handle): gives the handle of a stream.
- [`quic_conn_index`](#function-quic_conn_index): gives the slot index of a connection.
- [`quic_conn_at`](#function-quic_conn_at): gives the connection slot of an index.
- [`quic_stream_at`](#function-quic_stream_at): gives the stream slot of an index.
- [`quic_stream_index`](#function-quic_stream_index): gives the slot index of a stream.
- [`quic_alloc_slot`](#function-quic_alloc_slot): takes a free slot.
- [`quic_vlen`](#function-quic_vlen): gives the length of a varint.
- [`quic_vput`](packets.md#function-quic_vput): writes a varint.
- [`quic_vput2`](#function-quic_vput2): writes a 2-byte varint.
- [`quic_vget`](#function-quic_vget): reads a varint.
- [`quic_put16`](#function-quic_put16): writes 2 bytes big endian.
- [`quic_put24`](#function-quic_put24): writes 3 bytes big endian.
- [`quic_get24`](#function-quic_get24): reads 3 bytes big endian.

### Types

- [`Config`](#type-config): the input of `quic_init`.
- [`Tick`](#type-tick): the time and entropy of a step.
- [`Address`](#type-address): an IPv4 or IPv6 address and UDP port.
- [`ByteList`](#type-bytelist): a counted list of bytes (ARCHITECTURE.md section 6).
- [`StepResult`](#type-stepresult): the output of `quic_step`.
- [`Handle`](#type-handle): a connection or stream of the node.
- [`Event`](#type-event): an input of `quic_step`: a size, a kind, then the fields of the kind.
- [`DatagramEvent`](#type-datagramevent): kind DATAGRAM: a UDP datagram arrived.
- [`DialEvent`](#type-dialevent): kind DIAL: connect to a peer.
- [`OpenStreamEvent`](#type-openstreamevent): kind OPEN_STREAM: open a bidirectional stream.
- [`StreamWriteEvent`](#type-streamwriteevent): kind STREAM_WRITE: bytes for a stream.
- [`StreamCloseEvent`](#type-streamcloseevent): kind STREAM_CLOSE: no more bytes on a stream; a FIN follows the queue.
- [`StreamResetEvent`](#type-streamresetevent): kind STREAM_RESET: reset a stream both ways.
- [`CloseEvent`](#type-closeevent): kind CLOSE: close a connection.
- [`Action`](#type-action): an output of `quic_step`: a size, a kind, then the fields of the kind.
- [`SendAction`](#type-sendaction): kind SEND: a UDP datagram to send.
- [`WakeupAction`](#type-wakeupaction): kind WAKEUP: when the next step is due.
- [`ConnectedAction`](#type-connectedaction): kind CONNECTED: a connection is up.
- [`DialFailedAction`](#type-dialfailedaction): kind DIAL_FAILED: a DIAL ended without a connection.
- [`ClosedAction`](#type-closedaction): kind CLOSED: a connection is over.
- [`StreamOpenedAction`](#type-streamopenedaction): kind STREAM_OPENED: a stream is open.
- [`StreamDataAction`](#type-streamdataaction): kind STREAM_DATA: bytes of a stream, in order.
- [`StreamFinAction`](#type-streamfinaction): kind STREAM_FIN: the peer sends no more on a stream.
- [`StreamResetAction`](#type-streamresetaction): kind STREAM_RESET: the peer reset a stream, or stopped our side.
- [`StreamAckedAction`](#type-streamackedaction): kind STREAM_ACKED: the peer acknowledged bytes of a stream.

### Constants

- `QUIC_OK`: status 0: success.
- `QUIC_BUFFER_TOO_SMALL`: status 1: an output or scratch is too small.
- `QUIC_INVALID_ARGUMENT`: status 2: a value breaks a rule of its type.
- `QUIC_INVALID_PACKET`: status 3: a packet is too short or malformed.
- `QUIC_DECRYPT_FAILED`: status 4: the AEAD tag of a packet does not match.
- `QUIC_INVALID_CERT`: status 5: a certificate breaks a rule of the libp2p TLS spec.
- `QUIC_INVALID_CONFIG`: status 6: a config breaks a rule of its type.
- `QUIC_INVALID_EVENT`: status 7: an event breaks a rule of its kind.
- `QUIC_INVALID_KEY`: status 8: a host private key is out of range.
- `QUIC_VERSION`: the version of the Config and state layouts: 1.
- `QUIC_CFG_ACCEPT`: flag 1: accept connections from peers.
- `QUIC_SCRATCH_SIZE`: bytes of the scratch of `quic_step`: 14336.
- `QUIC_ACTIONS_MIN`: action bytes a step needs after the header: 2048.
- `QUIC_ERR_LOCAL`: reason 1: the application closed it.
- `QUIC_ERR_PEER`: reason 2: the peer closed it.
- `QUIC_ERR_IDLE`: reason 3: no packet within the idle timeout.
- `QUIC_ERR_HANDSHAKE_TIMEOUT`: reason 4: the handshake did not end in time.
- `QUIC_ERR_PROTOCOL`: reason 5: the peer broke a rule; the error is the code we sent.
- `QUIC_ERR_PEER_ID`: reason 6: the peer is not the one the DIAL named.
- `QUIC_ERR_VERSION`: reason 7: the peer speaks no version we do.
- `QUIC_ERR_LIMIT`: reason 8: no room for the connection.
- `QUIC_ERR_RESET`: reason 9: a stateless reset.

## Spec

- Document: [ARCHITECTURE.md](https://github.com/bitminetech/asm-standard/blob/2a19d3f7fa737af1c01720b6e891703e53a682aa/ARCHITECTURE.md) section 6, asm-standard at commit 2a19d3f.
- Document: [RFC 9000](https://www.rfc-editor.org/rfc/rfc9000) section 16.
- Section: the state, the step, its events and actions, and variable-length integers.

## Integration

| Item | Value |
|---|---|
| Startup | `quic_shell_clock` gives the seed for `quic_init`; `quic_shell_init` builds the shell context; `quic_shell_bind` opens UDP sockets |
| Event loop | The application owns it: it calls `quic_step` with a fresh tick and the events since the last step, and passes the events it did not handle again |
| Actions | After a step returns 0, `quic_shell_send` sends its SEND actions; the application handles the other actions |
| Wakeup | The application waits with `quic_shell_wait` until the WAKEUP time or a datagram, then reads with `quic_shell_receive` |
| Buffers | Scratch of `QUIC_SCRATCH_SIZE` bytes; action room of `QUIC_ACTIONS_MIN` bytes after the 24-byte header |
| Peer IDs | A DIAL names the peer ID to expect; CONNECTED gives the host key of the peer |
| libp2p protocols | The application runs multistream-select and its protocols on OPEN_STREAM, STREAM_WRITE, STREAM_CLOSE and the STREAM actions |
| Shutdown | `quic_shell_close` |
| Concurrency | One thread at a time for a state and its shell context |

## Function `quic_state_size`

Gives the bytes of the state that `quic_init` builds for a config.

### Signature

```
quic_state_size(config, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](#type-config) |
| `size` | output | u64 |

### Returns

- `QUIC_OK`: `size` holds the bytes.
- `QUIC_INVALID_CONFIG`: The config breaks a rule of its type.

### Caller must

- Supply an independently accessible 192-byte config prefix, including for invalid config contents.

### Function does

- Adds the fixed fields, the connection table, the stream table and the heap, at a multiple of 64.

### Function never

- Writes outside `size` and its own stack.
- Makes an OS call.

### Limits

- Stack: 152 bytes on x86-64 (return address included), 144 bytes on ARM64 and 160 bytes on RISC-V, including the layout call.

### ABI

- Role: L2.
- Symbol: `quic_state_size` (`_quic_state_size` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `config`, `size`.

### Reference

- [State size from the configuration layout](../../lean/Reference/QuicStateSize.lean).

### Proofs

The `equal` statements include the nested `quic_layout` call and the return
through the public ABI. [ARM64](../../lean/Expected/QuicStateSizeARM64.lean) ·
[x86-64](../../lean/Expected/QuicStateSizeX86.lean) ·
[RV64](../../lean/Expected/QuicStateSizeRV.lean).
[Proof notes](../formal/quic-state-size.md)

## Function `quic_init`

Builds a node with no connections.

### Signature

```
quic_init(config, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | [`Config`](#type-config) |
| `state` | output | u64 size, then the state |

### Returns

- `QUIC_OK`: The state is ready.
- `QUIC_INVALID_CONFIG`: The config breaks a rule of its type.
- `QUIC_BUFFER_TOO_SMALL`: The size field of the state is below what `quic_state_size` gives.
- `QUIC_INVALID_KEY`: A secp256k1 host key is 0 or not below the group order.

### Caller must

- Supply an independently accessible 192-byte config prefix, including for invalid config contents.

### Function does

- Lays out the tables and the heap as one free block.
- Keys the random bytes generator with the seed of the config.
- Derives the host public key and its PublicKey protobuf.
- Draws a P-256 certificate key and builds our certificate.

### Function never

- Writes outside the state and its own stack.
- Makes an OS call.

### Limits

- Stack: 3704 bytes on x86-64 (return address included), 3744 bytes on ARM64, 3856 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `quic_init` (`_quic_init` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `config`, `state`.

## Function `quic_step`

Runs the node for one step: events, timers, what the application hears, datagrams out, and the next wakeup.

### Signature

```
quic_step(state, tick, events, scratch, actions, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | the state of `quic_init` |
| `tick` | input | [`Tick`](#type-tick) |
| `events` | input | [`ByteList`](#type-bytelist) of [`Event`](#type-event) values |
| `scratch` | scratch | u64 size, then at least `QUIC_SCRATCH_SIZE` bytes |
| `actions` | output | [`ByteList`](#type-bytelist) of [`Action`](#type-action) values |
| `result` | output | [`StepResult`](#type-stepresult) |

### Returns

- `QUIC_OK`: The step ran; `actions` and `result` are written.
- `QUIC_BUFFER_TOO_SMALL`: The scratch is below `QUIC_SCRATCH_SIZE`, or `actions` below 24 + `QUIC_ACTIONS_MIN` bytes.
- `QUIC_INVALID_EVENT`: The events ByteList is malformed, or an event breaks a rule of its kind.

### Caller must

- Keep the tick time monotonic; a time below the last one counts as the last one.
- Give the events not handled again, first, in the next step.

### Function does

- Checks every event before it changes anything; a failed check changes nothing.
- Takes the events in order while 256 action bytes are left.
- Runs the timers of each connection, then tells the application what happened, then sends datagrams.
- Ends the actions with one WAKEUP: the earliest deadline, at most 60 s ahead, or now when events are left.

### Function never

- Writes outside the state, the scratch, `actions`, `result` and its own stack.
- Makes an OS call.

### Effects

- The SEND actions are datagrams to send; the others are for the application.

### Limits

- Stack: 3464 bytes on x86-64 (return address included), 3584 bytes on ARM64, 3840 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `quic_step` (`_quic_step` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `tick`, `events`, `scratch`, `actions`, `result`.

## Function `quic_layout`

Checks the configuration and calculates the portable state layout.

### Signature

```
quic_layout(config, extents, layout) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | Unvalidated [`Config`](#type-config) prefix |
| `extents` | input | Two little-endian u64 accessible lengths |
| `layout` | output | Four little-endian u64 result words |

### Returns

- `QUIC_OK` publishes the layout.
- `QUIC_BUFFER_TOO_SMALL` reports a layout extent below 32 bytes.
- `QUIC_INVALID_CONFIG` reports a config extent below 192 bytes or a config that violates a field rule.

### Caller must

- Supply eight-byte aligned pointers and nonwrapping accessible regions.
- Supply 16 readable bytes at `extents`. Word 0 gives the independently accessible config prefix length, and word 1 gives the writable layout length.
- Keep the inputs stable and the writable range disjoint from both inputs, executable or constant memory, and the callee's live stack.
- Treat both extent words and the validated numeric config fields as public. Key and seed bytes may be secret.

### Function does

- Checks output capacity before reading config data and checks the accessible config extent before its first config read.
- Checks the size field's lower bound of 192. Larger values advertise an extended config. This function only consumes the version 1 prefix.
- Writes total state bytes at offset 0, the connection table offset at 8, the stream table offset at 16 and the heap offset at 24.
- Starts the connection table at byte 1480, stores 2520 bytes per connection and 352 bytes per stream, and rounds the following heap offset up to a multiple of 64. The state ends after the heap.
- Leaves the entire layout buffer unchanged on either nonzero status. On success, bytes from offset 32 onward remain unchanged.

### Function never

- Reads either key or seed bytes, or the pre-call contents of the output.
- Retains a borrowed pointer, calls another function or makes an OS call.

### Limits

- The configured maxima put the total state size below 2^41 bytes.
- Stack of its own is eight bytes on x86-64 for the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_layout`, local to its object.
- Convention: the core ABI for each ISA in ARCHITECTURE.md section 6.
- Argument order: `config`, `extents`, `layout`.

### Reference

- [`Quic.Layout.evaluate`](../../lean/Reference/QuicLayout.lean) defines the validation, status and layout using the requirements and headers from asm-quic `c3ba146fb3891f5e8438655dad3038f0f37184d6` and ETHLIB `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` for byte order.

### Proofs

- The registered `equal` targets cover [x86-64](../../lean/Expected/QuicLayoutX86.lean), [ARM64](../../lean/Expected/QuicLayoutARM64.lean) and [RV64GC](../../lean/Expected/QuicLayoutRV.lean). [Development evidence](../formal/quic-layout.md) records the checked scope.


## Function `quic_check_addr`

Checks an address.

### Signature

```
quic_check_addr(addr, valid) -> 0
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `addr` | input | [`Address`](#type-address) |

### Outputs

| Name | Role | Type |
|---|---|---|
| `valid` | output | u64 |

### Caller must

- Supply a readable, 8-byte aligned 32-byte Address and a writable, 8-byte aligned 8-byte output.
- Keep the output disjoint from the Address, code and stack.

### Function does

- Stores 1 for family 4 or 6 and an unsigned port below 65536. Stores 0 for every other pair.
- Returns status 0.

### Behaviour source

- The pinned asm-quic [Address layout](#type-address) and metadata check define the predicate. The pinned ETHLIB QUIC modules do not define this host-side Address format. [Local Lean reference](../../lean/Reference/QuicCheckAddr.lean).

### Function never

- Reads the IP bytes or the old output value.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_check_addr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `addr`, `valid`.

### Proof claim

The target-qualified `equal` theorems are registered for Linux, Windows and macOS on x86-64 and ARM64, and for Linux on RISC-V. [Expected statements and linked evidence](../models/quic-check-addr.md#linked-evidence).

## Function `quic_check_event`

Checks the leading portable event in an unvalidated byte range.

### Signature

```
quic_check_event(event, room, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | Input | Aligned storage containing at least `room` readable bytes, possibly malformed |
| `room` | Input | Aligned u64 byte count |
| `valid` | Output | Aligned u64 Boolean |

### Returns

- Returns `QUIC_OK` on every permitted input. Malformed events produce zero in `valid`.

### Caller must

- Supply stable, accessible inputs and an exclusive output, with the separation and stack requirements of section 6. A zero byte count requires no event data.

### Function does

- Writes one exactly when the leading [Event](#type-event) has a known kind, an eight-byte multiple size between 16 and the supplied extent and the required kind-specific sizes and field bounds.
- Checks both embedded address families and ports through [quic_check_addr](#function-quic_check_addr) for DATAGRAM and DIAL. Accepts unused room after a variable-length payload.
- Treats the size, kind, address family, port, byte counts, peer length and close or reset code as public metadata. Payload and peer identity bytes remain private.

### Function never

- Reads a field beyond the supplied range, reads payload bytes, changes input or retains a pointer.

### Effects

- Writes the validity word and uses temporary stack space. No state changes, resource transfers or external actions.

### Limits

- Uses 16 bytes of stack on ARM64 and RISC-V, and 24 bytes including both return addresses on x86-64.

### ABI

- Role: L0.
- Symbol: `quic_check_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pass pointers in the order `event`, `room`, `valid`.

### Proofs

The `equal` statements for [ARM64](../../lean/Expected/QuicCheckEventARM64Targets.lean),
[x86-64](../../lean/Expected/QuicCheckEventX86_64Targets.lean) and
[RV64GC](../../lean/Expected/QuicCheckEventRISCV64Targets.lean) cover all seven
event kinds, malformed input and both nested address checks. See the
[verification scope](../formal/quic-check-event.md).

## Function `quic_event`

Hands an event to the function of its kind.

### Signature

```
quic_event(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`Event`](#type-event) |

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_event`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `event`.

## Function `quic_on_dial`

Starts a client connection.

### Signature

```
quic_on_dial(event)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | [`DialEvent`](#type-dialevent) |

### Function does

- Draws a first Destination Connection ID of 8 bytes.
- Derives its Initial keys and sends a ClientHello.
- Adds DIAL_FAILED with `QUIC_ERR_LIMIT` when no slot or heap is free.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_dial`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `event`.

## Function `quic_on_close`

Processes a local request to close a connection (RFC 9000 section 10.2.1).

### Signature

```
quic_on_close(event, state) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `event` | input | 32-byte [CloseEvent](#type-closeevent) |
| `state` | state | Portable node state with a connection table |

### Returns

- Status zero, including stale handles and repeated requests.

### Caller must

- Supply stable, 8-byte aligned event bytes and exclusive, aligned node state with the independently established table extent required by [connection lookup](#function-quic_conn).
- Separate the event and state from each other, the stack and linked code. Maintain access through return. Use ordinary RAM with stable translation on Linux RV64.
- Treat the addresses, clock snapshot, handle, lookup fields, lifecycle, timing fields and whether the old reason is zero as public. Keep invocation timing independent of the application code and unrelated state.

### Function does

- Resolves the handle at event offset 16 with [`quic_conn`](#function-quic_conn). A missing connection or lifecycle at least 3 leaves state unchanged.
- Sets the application-close flag and invokes [`quic_conn_close`](connections.md#function-quic_conn_close) with the selected slot, clock at node offset 208, application error at event offset 24 and a private word holding `QUIC_ERR_LOCAL`.
- Preserves a nonzero existing reason. The closing transition queues the close frame, sets the closing deadline and cancels the loss and ping timers.

### Function never

- Changes event bytes, retains a pointer, accesses unrelated slots for writing or makes an OS call.

### Limits

- Including nested calls and return addresses, at most 88 bytes of stack on x86-64, 96 on ARM64 and 80 on RV64.
- At most 160 retired instructions including callees.

### ABI

- Role: L0. Local symbol `quic_on_close` uses the core ABI in section 6.
- Pass pointers in signature order. The integer result register holds the status.

### Reference

- [Application close policy](../../lean/Reference/QuicOnClose.lean), [handle resolution](../../lean/Reference/QuicSlot.lean) and [local closing transition](../../lean/Reference/QuicConnClose.lean).

### Proofs

- `equal` — [Application close and nested calls](../formal/quic-on-close.md).

## Function `quic_connections`

Runs every connection for the step.

### Signature

```
quic_connections()
```

### Function does

- Runs the timers, tells the application, sends datagrams and sets the wakeup of each connection in use.
- Frees a connection that is over once the application heard it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_connections`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.

## Function `quic_conn_timers`

Runs the timers of a connection.

### Signature

```
quic_conn_timers()
```

### Function does

- Ends closing or draining.
- Ends a handshake past its deadline with `QUIC_ERR_HANDSHAKE_TIMEOUT`.
- Ends an idle connection with `QUIC_ERR_IDLE`, silently.
- Runs the loss detection timer.
- Asks for a PING when the keep-alive is due.
- Drops the previous receive keys when their time is up.
- Starts a key update when one is due.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 80 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_conn_timers`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.

## Function `quic_conn_tell`

Reports connection and stream events to the application.

### Signature

```
quic_conn_tell(state, offset, reserve, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | Input/output | Node state including the connection, streams and allocator |
| `offset` | Input | Little-endian u64 byte offset of the connection from the state base |
| `reserve` | Input | Little-endian u64 byte count to keep available in the action list |
| `actions` | Input/output | Action ByteList with a 24-byte header and an aligned byte count |

### Returns

Returns `QUIC_OK`, including when notifications have to wait for more room.

### Caller must

- Supply aligned buffers of the declared extents. Keep writable storage separate from other arguments, code and stack. The action payload starts at offset 24 and its existing count must fit.
- Select a live connection with a 32-byte address, a role of 0 or 1 and a peer key of at most 128 bytes. Maintain a valid stream directory with an acyclic list of live slots owned by this connection.
- Supply disjoint stream queues, valid allocator links and sufficient flow-control credit for all buffered data. Each active stream must meet the [stream notifier's requirements](streams.md#function-quic_stream_tell).

### Function does

- Appends a pending CONNECTED before reporting any streams. The 216-byte record includes the handle, tag, direction, socket, address and peer key with zero padding. If it cannot fit, leaves the event pending.
- Visits the active, known connection's streams in list order. Saves each successor before delivery can release a slot. Each visit uses the remaining action capacity and updated connection credit.
- For a closing connection with a pending termination, appends CLOSED if known or DIAL_FAILED for an unknown outbound connection. Clears the pending flag on publication or silently for an unknown inbound connection. Keeps the flag if the required 48 bytes do not fit.

### Function never

- Makes an OS call, releases the connection, spends reserved action space or overwrites earlier records.

### Limits

- Own stack use is 160 bytes on x86-64 including the return address, 160 bytes on ARM64 and 176 bytes on RISC-V.
- Including nested calls the bounds are 456 bytes on x86-64, 448 bytes on ARM64 and 496 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_conn_tell`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `offset`, `reserve`, `actions`.

### Reference

The [Lean reference](../../lean/Reference/QuicConnTell.lean) specifies the notification order, encoded bytes and updated cursor. The [linked tests](../../tests/verification/check_conn_tell_linked_vectors.py) compare the resulting arena and action storage against [Lean records](../../tests/verification/QuicConnTellReferenceVectors.lean).

### Proofs

- The `equal` statements cover connection events, stream traversal and release, action bytes and paired execution traces on all seven targets. [x86-64](../../lean/Expected/QuicConnTellX86Machine.lean) · [ARM64](../../lean/Expected/QuicConnTellARM64Machine.lean) · [RV64](../../lean/Expected/QuicConnTellRISCV64Machine.lean) · [Assumptions and checks](../formal/quic-conn-tell.md)

## Function `quic_conn_deadline`

Accumulates the earliest wakeup for one connection.

### Signature

```
quic_conn_deadline(conn, node, wake) -> status
```

### Arguments

| Name | Role | Type |
| --- | --- | --- |
| `conn` | input | One 2520-byte connection record |
| `node` | input | The first 216 bytes of node state, through the current clock |
| `wake` | state | One initialized unsigned 64-bit wake time in microseconds |

### Returns

- Status zero on every path. The updated wake time is the unsigned minimum of the prior wake and all eligible times.

### Caller must

- Supply independently bounded, 8-byte aligned buffers and a valid return site. Keep the input bytes stable and the wake word exclusive through return. Separate the wake word from both inputs, the stack and code.
- Treat the addresses, lifecycle, handshake completion, clock, timeout and eligible deadlines as public scheduling data. Keep call timing and use of the result independent of unrelated private fields.

### Function does

- For a finished connection (state 5), consider only the node clock at byte 208.
- Otherwise consider loss, idle, closing, ping, previous-key expiry and the application packet space ACK time, in that order. All ones represents an absent time.
- If the connection is unfinished and bit 4 of the flags is clear, also consider the start time plus 1000 times the configured handshake timeout in milliseconds. Arithmetic uses the low 64 bits.
- Pass each eligible time and the same wake pointer to [`quic_wake_at`](#function-quic_wake_at).

### Function never

- Changes the connection or node inputs, retains a pointer, makes an OS call or accesses unrelated private fields.

### Limits

- At most seven calls to `quic_wake_at`. Including callees and return addresses, the stack bounds are 56 bytes on x86-64, 64 bytes on ARM64 and 48 bytes on RV64.
- At most 128 retired instructions including callees on each ISA.

### ABI

- Role: L0. Local symbol `quic_conn_deadline` uses the core ABI in section 6.
- The caller supplies pointers to the connection, node header and wake word in that order. The integer result register holds the status.

### Reference

- The node wakeup policy uses the timer fields in [the internal layout](../../include/state.inc) and [the handshake timeout](../../include/quic.inc). The loss timer is set separately by [loss recovery](recovery.md#function-quic_set_loss_timer).

### Proofs

The [`equal` proof](../formal/quic-conn-deadline.md) covers the timer selection,
each call to `quic_wake_at` and the return to `quic_connections`.

## Function `quic_copy`

Copies the declared span of source bytes to a separate destination.

### Signature

```
quic_copy(dst, src, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | Writable byte span of exactly `n` bytes |
| `src` | input | Readable byte span of exactly `n` bytes |
| `count` | input | Aligned 8-byte little-endian unsigned length `n` |

### Caller must

- Pass an eight-byte-aligned pointer to each buffer and establish its accessible extent independently of the length stored in `count`.
- Keep the destination disjoint from the source, count, code, constants, and the callee's stack. Keep the source and count readable until return.
- Treat the length and pointers as public and the source bytes as data disclosed only through the destination.
- On x86-64, clear the direction flag before entering the function.

### Function does

- Writes the source bytes in order to the destination and returns status `0`.
- For an empty span, reads the count and returns without accessing source or destination bytes.

### Function never

- Makes an OS call.
- Reads the destination or writes outside it.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_copy`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `dst`, `src`, `count`.
- Callers compute the next destination cursor locally. They copy unaligned slices and compact owned buffers inline.

### Proof claim

The `equal` development baseline covers Linux x86-64, ARM64 and RV64GC,
macOS x86-64 and ARM64, and Windows x86-64 and ARM64. The expected
statements and development build identities are listed with the replay
instructions. [Copy proof evidence](../formal/quic-copy.md)

The Lean reference snapshots the source span and uses `EthLib.Base.packBytes`
and `EthLib.Base.readBytes` from ETHLIB commit
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. For Lean 4.29.1 replay, the
ETHLIB compatibility patch substitutes the theorem names `dif_pos` and
`dif_neg` for `dite_eq_left` and `dite_eq_right` in the proof of
`xorByteArray_size`. The byte reference definitions are identical to the
pinned source.

## Function `quic_zero`

Zeroes bytes.

### Signature

```
quic_zero(dst, count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | Exactly `*count` bytes |
| `count` | input | little-endian u64 byte count |

### Caller must

- Supply eight-byte-aligned pointers and a readable count word, including for zero bytes.
- Establish the writable destination extent independently and keep the span free of wrap and disjoint from the count word, code, constants and callee stack.

### Function does

- Reads the count word and writes zero to exactly that many destination bytes.
- Returns status `0`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_zero`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `dst`, `count`.

### Verification

The linked `equal` development proofs cover Linux x86-64, ARM64 and RV64GC,
and Windows and macOS x86-64 and ARM64. [Zeroing proof evidence](../formal/quic-zero.md)

## Function `quic_equal`

Compares two byte spans in constant time.

### Signature

```
quic_equal(a, b, count, equal) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `a` | input | byte span of `count` bytes |
| `b` | input | byte span of `count` bytes |
| `count` | input | u64 |
| `equal` | output | u64 |

### Caller must

- Provide eight-byte-aligned input bases with independent readable extents covering the public count. The two spans may overlap.
- Provide an aligned readable count word and an aligned exclusive output word disjoint from inputs, executable code, constants and callee stack.

### Function does

- Reads both spans in full, writes the little-endian word 1 if they are equal or 0 otherwise, and returns status 0.
- For a zero count, writes 1 without accessing either byte span.
- Erases the comparison temporaries in registers and condition flags before return.

### Function never

- Changes the input bytes or the count.
- Selects an address or a branch based on the contents of the spans, or stops at the first mismatch.

### Limits

- The caller supplies the accessible extents of both byte spans. Their addresses and the count are public. Both span bases are eight-byte aligned. The read-only inputs may overlap.
- The count and result words are eight-byte aligned. The result word is disjoint from all inputs, code, constants, and the callee's stack. Only the result word is writable.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_equal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: pointers to `a`, `b`, `count`, and `equal`.
- The comparison bit in `equal` is the only byte-content-dependent outcome.

### Verification

The `equal` proof covers the result, ABI, memory footprint, termination and public trace on all seven core targets. See the [target-qualified expected statements](../formal/quic-equal.md).

## Function `quic_heap_alloc`

Allocates a block from the state's buddy heap.

### Signature

```
quic_heap_alloc(state, requested, payload) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized state buffer with its complete heap backing |
| `requested` | input | Little-endian u64 usable byte count |
| `payload` | output | Little-endian u64 state-relative payload offset |

### Caller must

- Supply an eight-byte-aligned, writable state buffer. Its independently
  accessible extent must match its size word and contain the entire heap.
- Lend an eight-byte-aligned, read-only request word and an eight-byte-aligned,
  writable result word until return.
- Keep state, request, result, code and callee stack in disjoint, nonwrapping ranges.
- Supply a complete heap partition into aligned power-of-two blocks of order
  6 or greater. Each free list must contain precisely the free blocks of its
  order, with consistent forward and backward links.
- Set the heap used count to the sum of allocated block sizes.
- Treat buffer addresses, request size, heap size and start, free-list heads
  and the selected head's successor as public.

### Function does

- Selects the first block on the smallest nonempty free list whose order can
  hold the requested bytes and the 16-byte header.
- Removes that block, then splits its lower half until it reaches the
  required order. Each upper half becomes the sole free block of its order.
- Marks the retained block allocated and adds its full size to heap used.
  The returned offset addresses the usable bytes after the header.
- Writes payload offset 0 and leaves the state intact if no block fits,
  including when the request plus the header exceeds the u64 range.
- Returns status 0 for both outcomes.

### Function never

- Modifies the request word.
- Writes outside the affected state fields and the result word.
- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- Each of the eight call sites borrows two eight-byte words in its caller's stack frame.

### ABI

- Role: L0.
- Symbol: `quic_heap_alloc`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `requested`, `payload`.
- Outputs: `payload`.

### Reference

The independent reference uses the buddy heap requirements and encoding in
asm-quic `a68c538af15739ed52b7bf5d74852c918cf6937e`, and the little-endian
byte conversion definitions from ETHLIB `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
[Reference](../../lean/Reference/QuicHeapAlloc.lean)

### Proofs

The `equal` statements specify the payload and state bytes, permitted
accesses, ABI and memory frames, bounded termination and public observations
on all seven targets. [ARM64](../../lean/Expected/QuicHeapAllocARM64.lean) ·
[x86-64](../../lean/Expected/QuicHeapAllocX86.lean) ·
[RISC-V](../../lean/Expected/QuicHeapAllocRISCV64.lean).
The [verification report](../formal/quic-heap-alloc.md) links the proofs.

## Function `quic_heap_free`

Frees a heap block and coalesces any free buddies.

### Signature

```
quic_heap_free(state, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized state buffer with its complete heap backing |
| `offset` | input | Little-endian u64 state-relative payload offset or zero |

### Caller must

- Supply an eight-byte-aligned, writable state buffer with an independently accessible extent that agrees with its size header.
- Supply an eight-byte-aligned, read-only offset word in a disjoint buffer.
- Keep state, offset, code and the callee stack in disjoint, nonwrapping ranges.
- Supply a complete buddy heap partition and consistent free lists and used count, as required by `quic_heap_alloc`.
- Pass zero or the payload offset of a currently allocated block.
- Treat allocator topology and the chosen offset as public.

### Function does

- Leaves state unchanged for offset zero.
- Decrements heap used by the original allocated block size.
- Removes each adjacent same-order free buddy from its list and joins it with the released block.
- Inserts the joined block at the head of its final order's free list.
- Returns status zero.

### Function never

- Changes the offset input word.
- Writes outside heap metadata in the state.
- Calls another function or makes an OS call.

### Limits

- Callee stack use is 8 bytes on x86-64 including the return slot, and 0 bytes on ARM64 and RISC-V.
- All 16 immediate call sites borrow an eight-byte offset word from their caller's frame.
- Every merge raises the order by one, up to the top heap order.

### ABI

- Role: L0.
- Symbol `quic_heap_free`, internal to the library.
- Core ABI for each ISA.
- Argument order `state`, `offset`.

### Reference

The independent reference uses the buddy heap requirements and encoding in
asm-quic `290657c9a4889bcab3686169a4996e252527d09a`, the shared allocation
partition and free-list definitions, and the ETHLIB byte-order interface pinned
at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
[Lean reference](../../lean/Reference/QuicHeapFree.lean)

### Proofs

The `equal` statements cover the seven linked profiles. They specify reference
byte equality, bounds, ABI and memory frames, termination, and public
observations. [ARM64](../../lean/Expected/QuicHeapFreeARM64.lean) ·
[x86-64](../../lean/Expected/QuicHeapFreeX86.lean) ·
[RISC-V](../../lean/Expected/QuicHeapFreeRISCV64.lean). The linked theorems and
replay evidence are listed in the [verification report](../formal/quic-heap-free.md).

## Function `quic_heap_room`

Gives the usable byte count of a heap block.

### Signature

```
quic_heap_room(order, room) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `order` | input | Four-byte little-endian `u32` at `HB_ORDER` |
| `room` | output | Eight-byte little-endian `u64` |

### Returns

- `0` on completion.

### Caller must

- Supply a four-byte-aligned readable order field from an allocated block. Its public order is in `6..40`.
- Supply an eight-byte-aligned writable result disjoint from the order field and executable code.
- Meet the core ABI return and stack requirements.

### Function does

- Writes `2^order - HB_HEADER` to `room`.
- Reads exactly the four order bytes and commits exactly the eight result bytes.
- Preserves the input, all bytes outside the output, and the core ABI nonvolatile state.

### Function never

- Makes a call, performs an OS action, or accesses other heap metadata.
- Uses secret data in its control flow, addresses, or result.

### Limits

- Stack of its own is 8 bytes on x86-64 (including the return address) and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_heap_room`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `order`, `room`.

### Reference

- [Lean heap capacity](../../lean/Reference/QuicHeapRoom.lean) follows the order bounds and block header in the internal heap layout.

### Proofs

- [`equal` for the seven target profiles](../formal/quic-heap-room.md), including the capacity conversion in `quic_conn_new`.

## Function `quic_random`

Draws exactly `n` bytes from the node generator.

### Signature

```
quic_random(dst, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | `n` bytes |
| `n` | input | u64 |

### Caller must

- Supply the node in the core state register. Give read access to the
  32-byte key at node offset 224 and exclusive read and write access to
  the eight-byte counter at offset 256. Both fields must be eight-byte aligned.
- Provide `n` writable bytes at `dst` at any alignment. Keep the output,
  generator fields, private stack and executable images disjoint. Provide
  a valid return address and the stack space below.
- Treat the key, counter, output and scratch space as private. Choose the
  length, addresses and invocation timing independently of secret data.

### Function does

- For each block, hash the key followed by the current little-endian
  counter using SHA-256. Increment the counter modulo 2⁶⁴ and copy up to
  32 bytes of the digest to the next output position.
- Consume the last block even when only part of it is requested. A
  zero-length request leaves the counter unchanged. Return without a status.

### Function never

- Modify the key, write past the requested output or make an OS call.
- Choose a branch or a memory address based on the key, counter or digest.

### Limits

- The wrapper uses 208 bytes on x86-64 including the return word, 208 on
  ARM64 and 224 on RISC-V. Including nested calls, provide 712 bytes below
  the entry stack pointer on x86-64 plus the incoming return word, 624 bytes
  on ARM64 and 704 bytes on RISC-V.
- The modeled execution takes at most 32 steps plus 5,843 per block.
  The number of blocks is `ceil(n / 32)`.

### Reference

- The [Lean reference](../../lean/Reference/QuicRandom.lean) defines the output and counter.
  The [`equal` proof](../formal/quic-random.md) covers the wrapper, SHA-256,
  both copy paths, register restoration and two-run traces.

### ABI

- Role: L0.
- Symbol: `quic_random`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9.
- Argument order: `dst`, `n`.

## Function `quic_reseed`

Mixes entropy into the random bytes generator.

### Signature

```
quic_reseed(entropy)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `entropy` | input | 32 bytes |

### Caller must

- Supply the node in the core state register. Give exclusive read and write
  access to the 32-byte key at node offset 224 and read access to 32 bytes
  of entropy. Both addresses must be eight-byte aligned.
- Keep the node, entropy, executable images and private stack disjoint.
  Supply a valid return address and the stack space below.
- Treat both inputs and the resulting key as secret. Keep scratch registers
  and stack contents private. Choose invocation timing and addresses
  independently of secret bytes.

### Function does

- Replace the key with SHA-256 of the old key followed by the entropy.
  Return to the caller without a status result.

### Function never

- Change the generator counter, write to the entropy buffer or make an OS call.
- Choose a branch or a memory address based on the key or entropy bytes.

### Limits

- The wrapper uses 192 bytes on x86-64 including its incoming return word,
  192 on ARM64 and 208 on RISC-V. Including SHA-256, provide 696 bytes below
  the entry stack pointer on x86-64 plus the incoming return word, 608 bytes
  on ARM64 and 688 bytes on RISC-V.
- The complete call takes at most 10,500 modeled instructions.

### Reference

- The [Lean reference](../../lean/Reference/QuicReseed.lean) defines the key update.
  The [`equal` proof](../formal/quic-reseed.md) covers the linked wrapper,
  the SHA-256 call, the return and two-run traces.

### ABI

- Role: L0.
- Symbol: `quic_reseed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9.
- Argument order: `entropy`.

## Function `quic_action`

Appends a zero-initialized queued action header and payload.

### Signature

```
quic_action(actions, request, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | state | ByteList of Action values with the complete `size` extent readable and writable |
| `request` | input | 16 bytes holding the little-endian u64 kind and size in that order |
| `offset` | output | 8 writable bytes for a little-endian u64 |

### Returns

- `QUIC_OK`: Appended the action and wrote its list-relative byte offset.
- `QUIC_BUFFER_TOO_SMALL`: Fewer than the requested action's bytes remain.

### Caller must

- Provide 8-byte-aligned arguments with non-wrapping extents. Keep writable extents disjoint from other arguments, code and the callee's stack.
- Set the ByteList offset to 24 and count to a multiple of eight at most `size - 24`.
- Provide an action size that is a multiple of eight, includes the 16-byte common header and covers the fields and payload the caller will populate for the requested kind.
- Reserve room for later required actions before calling. Read the returned offset only after success.

### Function does

- Append the action at byte `24 + count`, store the requested size and kind and clear every remaining byte of the new action.
- Advance count by the action size and store the action's byte offset.
- Preserve the complete ByteList and output on insufficient room.
- Use only the public list geometry and requested size for control and addresses. The committed action header publishes the supplied kind.

### Function never

- Makes an OS call, submits a queued action, reads the previous output or uses the previous payload bytes.

### Limits

- The only stack access is the caller's 8-byte return slot on x86-64.
- Work is constant on insufficient room and linear in the requested size on success.

### ABI

- Role: L0.
- Symbol: `quic_action`, local to the core object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `actions`, `request`, `offset`.

### Reference

- [Lean action append and rollback](../../lean/Reference/QuicAction.lean), derived from the internal Action and ByteList layouts and the queued append requirement at asm-quic commit `94b23442fcb323bf6cc313ec8747717f15780d4a`.
- [`equal` expected statements and assumptions for all seven builds](../formal/quic-action.md).

## Function `quic_room`

Gives the queued action bytes available beyond the step's reserve.

### Signature

```
quic_room(actions, reserve, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `actions` | Input | ByteList header, readable 24 bytes |
| `reserve` | Input | Little-endian u64, readable 8 bytes |
| `result` | Output | Little-endian u64, writable 8 bytes |

### Returns

- `QUIC_OK` for every admitted call.

### Caller must

- Provide aligned buffers with non-wrapping extents and a valid core ABI return.
- Provide a ByteList with offset 24 and count at most its size minus 24.
- Keep inputs readable and immutable for the call and borrow the result exclusively.
- Keep the result disjoint from both input extents, code, constants and the callee stack.

### Function does

- Writes the greater of zero and size minus header, count and reserve.
- Preserves both inputs and every byte outside the result.

### Function never

- Makes a call, publishes actions or retains a borrowed buffer.

### Limits

- Stack of its own is 8 bytes on x86-64, including the return address, and 0 bytes on ARM64 and RISC-V.
- Retires at most 12 instructions.
- The architectural address trace depends only on argument and code addresses, and the x86-64 return stack address. Timing assumes ordinary RAM and fixed costs for retired instructions and accesses on each target.

### ABI

- Role: L0.
- Symbol is `quic_room`.
- Uses the core ABI in the argument order above.

### Reference

- [Local action ByteList and wakeup reserve requirements](../../lean/Reference/QuicRoom.lean).

### Proofs

- `equal` establishes the fetched baseline on the seven supported targets. [Statements and linked evidence](../models/quic-room.md#registration)

### Test vectors

- [Boundary cases derived from the local list layout and reserve](../../tests/lean/QuicRoomVectors.lean).

## Function `quic_wake_at`

Brings the wakeup forward.

### Signature

```
quic_wake_at(time, wake) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `time` | input | Pointer to an initialized little-endian u64 deadline |
| `wake` | state | Pointer to an initialized writable little-endian u64 deadline |

### Returns

- `QUIC_OK` (0) for every valid call.

### Caller must

- Provide two accessible 8-byte regions at 8-byte-aligned addresses.
- Keep the regions disjoint from each other, the code, constants and the callee's stack and return slot.
- Keep the words stable against concurrent access during the call.
- Represent each deadline as unsigned monotonic microseconds or `NONE` (all bits set).

### Function does

- Reads each deadline word once.
- Stores `time` to `wake` exactly when `time` is strictly earlier in unsigned order. An absent requested deadline leaves the current wake unchanged.
- Preserves all memory outside the wake word.

### Function never

- Increases the current deadline or stores a word on an equal-time comparison.
- Makes a call or starts pending work.

### Effects

- Borrows both pointers until return.
- The branch and the conditional store depend on the public deadline words. The argument addresses and return linkage are public.

### Limits

- Stack of its own is 8 bytes on x86-64 with the return address included and 0 bytes on ARM64 and RISC-V.
- Performs no OS calls.

### ABI

- Role: L0.
- Symbol is `quic_wake_at`, local to its object.
- Uses the core ABI in ARCHITECTURE.md section 6.
- Argument order is `time`, `wake`.

### Reference

- Appendix A.8 selects the earliest loss time across packet number spaces and uses a strict earlier-time test when computing the PTO time. This node uses the same earliest-time operation to combine the resulting recovery deadline with its other eligible timers. The pinned EthLib QUIC modules cover wire encoding, packets, keys, protection and TLS. [RFC 9002 Appendix A.8](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.8) · [Pinned EthLib QUIC modules](https://github.com/ethereum/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic) · [Local Lean reference](../../lean/Reference/QuicWakeAt.lean)

### Proofs

- [`equal` for the seven target profiles](../formal/quic-wake-at.md).

## Function `quic_slot`

Finds the slot of a handle.

### Signature

```
quic_slot(table_offset, count, stride, handle, state, slot_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table_offset` | input | Aligned little-endian u64 state-relative table offset |
| `count` | input | Aligned little-endian u64 slot count |
| `stride` | input | Aligned little-endian u64 slot size in bytes |
| `handle` | input | Aligned little-endian u64 [handle](#type-handle) |
| `state` | input | Read-only, 8-byte-aligned node state |
| `slot_offset` | output | Aligned little-endian u64 state-relative slot offset, or zero |

### Returns

- Status `0` for every valid call, including when the handle has no live slot.

### Caller must

- Supply the table offset and count from the same well-formed connection or stream table in the state and the corresponding slot stride.
- Supply an independently established readable state extent containing the complete table. The table starts at a positive offset.
- Lend readable input buffers and an exclusive eight-byte output buffer disjoint from the inputs, code and the callee's stack.
- Keep the state and caller frame separate. Lend aligned words and maintain exclusive ownership of the result until return. Treat the argument addresses, table offset, count, stride, handle, selected generation and matching occupancy as public. The caller controls preparation, invocation timing and use of the returned offset.

### Function does

- Uses the low 32 bits of the handle as the unsigned slot index. Reads a candidate's generation only when the index is below the count, then reads its in-use word only when the generation matches the high 32 bits of the handle.
- Writes the state-relative byte offset of the candidate if its in-use word is nonzero. Writes zero for an out-of-range index, a generation mismatch or an unused slot.
- Preserves state and memory outside the output word.

### Function never

- Makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address, and 0 bytes on ARM64 and RISC-V.
- Retires at most 16 instructions on x86-64 and 19 on ARM64 and RV64.

### ABI

- Role: L0. Local symbol `quic_slot`.
- Uses the core ABI in Section 6 of ARCHITECTURE.md. Receives pointers in signature order and returns status in the integer return register.
- `quic_conn` and `quic_stream` forward the handle and output pointers. Event handlers add the state base only to a nonzero result.

### Reference

- [Lean handle lookup](../../lean/Reference/QuicSlot.lean), based on the function requirements and the internal state table layouts.

### Proofs

- [`equal` for all seven target profiles](../formal/quic-slot.md).

## Function `quic_conn`

Finds the state-relative offset of a live connection.

### Signature

```
quic_conn(state, handle, slot_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Read-only, 8-byte-aligned node state |
| `handle` | input | Aligned little-endian u64 [handle](#type-handle) |
| `slot_offset` | output | Aligned little-endian u64 slot offset from the start of state |

### Returns

- Status zero for every call, including stale handles.

### Caller must

- Establish the readable extent of state independently. Its connection table starts at an aligned offset of at least 1480 and contains the declared number of 2520-byte slots.
- Lend a readable handle word and an exclusive writable output word disjoint from each other, state, code and stack. Keep these loans live through return.
- Treat the argument addresses, table location, count, handle, selected generation and matching occupancy as public as in [`quic_slot`](#function-quic_slot).

### Function does

- Passes the table offset and count at state bytes 912 and 920, a private stride word of 2520, and the supplied handle, state and output pointers to `quic_slot`.
- Writes the slot offset for an in-range index with matching generation and nonzero occupancy. Writes zero in every other case.

### Function never

- Changes the handle or state, retains a loan or makes an OS call.

### Effects

- Overwrites the entire output word. The caller adds the state base only for a nonzero result.

### Limits

- Including `quic_slot` and return addresses, stack use is at most 24 bytes on x86-64, 32 on ARM64 and 16 on RV64.
- Retires at most 27 instructions on x86-64, 32 on ARM64 and 34 on RV64, including the lookup.

### ABI

- Role: L0. Local symbol `quic_conn`.
- Pass pointers in signature order. Return status in the core ABI integer return register.

### Reference

- [Handle lookup](../../lean/Reference/QuicSlot.lean) with the connection table layout from [state.inc](../../include/state.inc).

### Proofs

- [`equal` for handle lookup across all seven target profiles](../formal/quic-lookups.md).

## Function `quic_stream`

Finds the state-relative offset of a live stream.

### Signature

```
quic_stream(state, handle, slot_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Read-only, 8-byte-aligned node state |
| `handle` | input | Aligned little-endian u64 [handle](#type-handle) |
| `slot_offset` | output | Aligned little-endian u64 slot offset from the start of state |

### Returns

- Status zero for every call, including stale handles.

### Caller must

- Establish the readable extent of state independently. Its stream table starts at an aligned offset of at least 1480 and contains the declared number of 352-byte slots.
- Lend a readable handle word and an exclusive writable output word disjoint from each other, state, code and stack. Keep these loans live through return.
- Treat the argument addresses, table location, count, handle, selected generation and matching occupancy as public as in [`quic_slot`](#function-quic_slot).

### Function does

- Passes the table offset and count at state bytes 928 and 936, a private stride word of 352, and the supplied handle, state and output pointers to `quic_slot`.
- Writes the slot offset for an in-range index with matching generation and nonzero occupancy. Writes zero in every other case.

### Function never

- Changes the handle or state, retains a loan or makes an OS call.

### Effects

- Overwrites the entire output word. The caller adds the state base only for a nonzero result.

### Limits

- Including `quic_slot` and return addresses, stack use is at most 24 bytes on x86-64, 32 on ARM64 and 16 on RV64.
- Retires at most 27 instructions on x86-64, 32 on ARM64 and 33 on RV64, including the lookup.

### ABI

- Role: L0. Local symbol `quic_stream`.
- Pass pointers in signature order. Return status in the core ABI integer return register.

### Reference

- [Handle lookup](../../lean/Reference/QuicSlot.lean) with the stream table layout from [state.inc](../../include/state.inc).

### Proofs

- [`equal` for handle lookup across all seven target profiles](../formal/quic-lookups.md).

## Function `quic_handle`

Packs a connection or stream slot index with its generation.

### Signature

```
quic_handle(state, table, stride, slot, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Portable QUIC state buffer |
| `table` | input | u64 state-relative table offset |
| `stride` | input | u64 bytes per slot |
| `slot` | input | u64 state-relative slot offset |
| `handle` | output | u64 packed handle |

### Returns

- `0` when the handle is written.

### Caller must

- Supply well-formed state and a slot within its connection or stream table.
- Supply the stride of the selected table, 2520 bytes for connections or 352 bytes for streams.
- Supply live, eight-byte-aligned input and output buffers of the declared sizes.
- Keep the output disjoint from the inputs, state, code and callee stack.

### Function does

- Computes the slot's zero-based index within the selected table.
- Writes the index in the low 32 bits and the full slot generation in the high 32 bits.

### Function never

- Modifies its inputs.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `table`, `stride`, `slot`, `handle`.

### Reference

- [Lean reference](../../lean/Reference/QuicHandle.lean) based on the pinned connection and stream layouts in this document and `include/state.inc`.

### Proofs

- `equal` covers both valid table layouts, the full generation word, output bytes, memory footprint and return convention. Expected statements cover [x86-64](../../lean/Expected/QuicHandleX86.lean), [ARM64](../../lean/Expected/QuicHandleARM64.lean) and [RV64GC](../../lean/Expected/QuicHandleRV.lean).
- [Linked development checks](../formal/quic-handle.md) record the checked targets and artifacts.

## Function `quic_conn_handle`

Writes the handle of a connection to an eight-byte output word.

### Signature

```
quic_conn_handle(state, conn, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | pointer to the read-only QUIC state |
| `conn` | input | pointer to a connection slot in that state |
| `handle` | output | pointer to a little-endian u64 |

### Caller must

- Supply a state and slot that satisfy the connection-table layout produced by `quic_layout`.
- Lend readable state and generation bytes and an eight-byte aligned, writable output word disjoint from state, code and the return address.

### Function does

- Writes the connection index in the low 32 bits and the unsigned generation from the first four slot bytes in the high 32 bits.
- Preserves all other memory and returns status 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: eight bytes for the x86-64 return address, zero bytes on ARM64 and RISC-V.
- Retired instructions: 11 on x86-64 and 13 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_conn_handle`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `conn`, `handle`.

### Reference

- [Connection handle reference](../../lean/Reference/QuicConnHandle.lean).

### Proofs

- The [registered `equal` statements](../formal/quic-conn-handle.md) bind all three action sites on the seven targets.

## Function `quic_stream_handle`

Gives the handle of a stream.

### Signature

```
quic_stream_handle(state, stream, handle) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | base of an initialized state, including the eight-byte stream table offset at byte 928 |
| `stream` | input | aligned address of a valid 352-byte slot from that state's stream table |
| `handle` | output | separately owned, eight-byte aligned, writable word |

### Caller must

- The state and slot obey the initialized layout from `include/state.inc`. The state region and the slot address do not wrap. The stream table offset and the slot's first four bytes are readable and stable for the call. The output is disjoint from the state, instruction spans and live stack.
- The caller supplies the fixed accessible output extent. This interface has no detectable capacity shortage or additional error status.

### Function does

- The call returns status 0 and writes the slot index to bits 0–31 and the slot's full unsigned generation to bits 32–63 in little-endian order. All other caller-owned memory and the state are preserved. The result's ownership stays with the caller.
- Read, write, fetch and retirement observations depend on public addresses and the admitted stream call profile. The stream stride is a public constant. Only the returned handle discloses the generation.
- The wrapper calls the linked local `quic_handle` with the projected table address, fixed stream stride word, computed state-relative slot offset word and the caller's output. The linked callee completes the handle store and returns status 0.

### Function never

- Changes state or caller-owned memory outside the output, issues OS operations, queues effects or retains pointers.

### Proofs

The [registered `equal` statements](../formal/quic-stream-handle.md) cover all seven targets and the return from the linked `quic_handle` call.

### Limits

- The maximum private stack use is 32 bytes below the input stack pointer on all three ISAs. x86-64 also reads its incoming eight-byte continuation. ARM64 uses a frame record. RISC-V saves the incoming return address in the private frame.

### ABI

- Role: L0.
- Symbol: `quic_stream_handle`, local to its object.
- Convention: core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `stream`, `handle`. Return status uses the integer return register.

### Calls

The five sites in `quic_stream_tell` call after reserving and allocating their actions. Each passes the state base and current valid stream slot maintained by its enclosing stream loop. Each supplies the action's aligned `QUIC_ACT_STREAM` word as output. The action storage is separate from the state and active stack. The data site uses the reserved variable-size record and the other sites use their fixed-size records, each of which contains the entire handle word.

| Action | Where the result is used |
|---|---|
| `STREAM_OPENED` | Publishes the new stream together with the connection handle and stream tag. |
| `STREAM_DATA` | Identifies the stream for the copied data and count. |
| `STREAM_FIN` | Identifies the stream before the receive flags mark FIN as reported. |
| `STREAM_RESET` | Identifies the stream for the reset code before the reset flags advance. |
| `STREAM_ACKED` | Identifies the stream for the acknowledged delta before advancing the reported count. |

### Reference

`Quic.StreamHandle.run` in `lean/Reference/QuicStreamHandle.lean` derives the expected result from the repository's internal stream slot layout and handle requirements. The reference source is frozen at `1545ef588bf47a6b628c7254e9279a63bc4f60cd`.

### Vectors and linked artifacts

The focused vectors cover every supported stream index from 0 through 1,048,575 with generations 0, 1, 65,535, 2³¹ and 2³²−1. The machine fixture checks zero status, the output word, the adjacent canaries and representative state and slot words. The Linux x86-64 runner, Linux ARM64 runner, Linux RISC-V runner and macOS ARM64 runner each passed all 5,242,880 focused cases. The Lean fixture in `tests/verification/QuicStreamHandleVectors.lean` checked the same inputs and expected status and value.

The earlier development artifacts are recorded in `integration/quic-stream-handle-linked-620a609.json` in the verification workspace, with SHA-256 `3900e8bcce78392c88b4d86c07a0554ef7cc7d641be48af74b2c0ddf14252405`. `lean/Expected/QuicStreamHandleImages.lean` records the exact wrapper image and the five incoming argument, call and rejoin windows for each profile. The proofs in `lean/Proofs/QuicStreamHandleReference.lean` check the linked call destinations, byte equality with the existing checked `quic_handle` body, and the arithmetic connection to the independent reference.

### Verification

The Linux, Windows and macOS x86-64 declarations in `lean/Proofs/QuicStreamHandleX86Call.lean` prove `Baseline.Equal` against the three corresponding types in `lean/Expected/QuicStreamHandleX86Call.lean`. The replay fetches every wrapper instruction and the linked `quic_handle` body, and proves the nested ABI preconditions from the wrapper's argument setup. The checked execution retires 25 instructions, restores the incoming continuation and preserves every byte outside the private frame and the output word.

The x86-64 expected source was sealed from `19dcb0a995c1e7585e11aebab29c7cd135891342` in `trusted/stream-handle-x86-equal-19dcb0a/source.tar` (SHA-256 `e821001768681539deb6927b190f8afc4db7b344263c3f105d7f5f3213f232d1`). On the verification VM, all three theorem types matched the sealed expected types. Lean 4.29.1 reported only `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh Proofs.QuicStreamHandleX86Call` passed. The logs are `stream-handle-agent/audit-x86/identity-axioms.log` and `stream-handle-agent/audit-x86/fresh.log`.

The three ARM64 declarations in `lean/Proofs/QuicStreamHandleARM64Call.lean` compose the fetched wrapper, the same checked callee and the fetched epilogue in 30 instructions. They prove the callee's entry obligations, trace footprint, memory frame, result, continuation, and preserved general-purpose registers and ambient state. The candidate-free expected closure from `c11ba810e0a5c48c33d2ac9ba70bdadec1ceed3c` is `trusted/stream-handle-arm-equal-c11ba81/source.tar` with SHA-256 `b71e6f247006aeecd2a0d09e8479f52b7ba31f5ec999478e43d07a72203e65da`. Lean 4.29.1 matched all three theorem types, found only `propext`, `Classical.choice` and `Quot.sound`, and passed `leanchecker --fresh Proofs.QuicStreamHandleARM64Call`. The logs are `stream-handle-agent/audit-arm64/identity-axioms.log` and `stream-handle-agent/audit-arm64/fresh.log`.

The Linux RISC-V declaration in `lean/Proofs/QuicStreamHandleRVCall.lean` proves `Baseline.Equal` against `lean/Expected/QuicStreamHandleRVCall.lean`. It composes 11 fetched wrapper instructions, 17 instructions from the checked `quic_handle` call and three fetched epilogue instructions. It derives the observed trace from the machine steps and proves the exact read and write footprint, the output word and status, the restored return address and stack pointer, the preserved registers and the physical memory frame. The entry contract identifies the ordinary RAM permissions and the virtual-to-physical mapping required by this replay.

The RISC-V expected closure was sealed from `d9aa800b02ed5cdb2dfcfc3326423834ffc4fbc3` in `trusted/stream-handle-rv-equal-d9aa800/source.tar` with SHA-256 `cf7e282d89b24fe2acdf25f7595599e13c9a6454e98350ebcbcfbe6b54e2b292`. The verification VM compiled the three sealed expected closures independently. `CheckScoped` checked all seven candidate theorem types against the separately compiled expected definitions and reported only `propext`, `Classical.choice` and `Quot.sound`. The seven exact image comparisons tied the Lean wrapper, nested body and five incoming windows to the bytes in the pinned ELF, PE and Mach-O runners. Fresh kernel replay passed in each sealed environment. The statement and fresh replay logs are under `stream-handle-agent/sealed-audit-pinned`. The linked byte and artifact hash logs are under `stream-handle-agent/sealed-audit`.

## Function `quic_conn_index`

Gives the slot index of a connection.

### Signature

```
quic_conn_index(table_offset, slot_offset, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table_offset` | input | Aligned little-endian u64 |
| `slot_offset` | input | Aligned little-endian u64 |
| `index` | output | Aligned little-endian u64 |

### Returns

- `0` for each valid call.

### Caller must

- Supply the connection table offset and the state-relative offset of the beginning of an existing slot in a well-formed state.
- Keep every complete connection slot within the state extent. The connection slot count is positive and below 65536.
- Lend readable input words and an exclusive output word disjoint from the state, inputs, executable code and callee stack until return.

### Function does

- Writes the slot offset minus the table offset divided by 2520, using the entire difference as the numerator.
- Preserves memory outside the output word.
- Returns after a fixed instruction sequence.

### Function never

- Changes the state or either input, retains a pointer or calls the OS.

### Limits

- Uses 8 stack bytes on x86-64 including the return address, and 0 on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `quic_conn_index`.
- Uses the core ABI in Section 6 of ARCHITECTURE.md.
- Receives `table_offset`, `slot_offset`, and `index` as pointers in that order.

### Reference

- [Lean connection index](../../lean/Reference/QuicConnIndex.lean).

### Proofs

- [Linked development `equal` evidence](../formal/quic-conn-index.md) for all seven profiles.

## Function `quic_conn_at`

Finds the state-relative byte offset of a connection slot.

### Signature

```
quic_conn_at(table_offset, index, slot_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table_offset` | input | Aligned little-endian u64 |
| `index` | input | Aligned little-endian u64 |
| `slot_offset` | output | Aligned little-endian u64 |

### Returns

- `0` for each valid call.

### Caller must

- Supply the connection table offset from a well-formed state and an index below its connection slot count.
- Keep the table and its complete slots within the state extent.
- Lend readable input words and an exclusive output word disjoint from state, inputs, code and the callee's stack.

### Function does

- Writes the table offset plus 2520 times the index into the output word.
- Preserves memory outside the output word.
- Returns after a fixed instruction sequence.

### Function never

- Changes the state or either input, retains a pointer or calls the OS.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address, and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Local symbol `quic_conn_at`.
- Uses the core ABI in Section 6 of ARCHITECTURE.md.
- Receives `table_offset`, `index` and `slot_offset` as pointers in that order.
- The caller adds the resulting offset to its preserved state base before accessing the slot.

### Reference

- [Lean connection-slot offset](../../lean/Reference/QuicConnAt.lean).

### Proofs

- [Linked development `equal` evidence](../formal/quic-conn-at.md) for all seven profiles.

## Function `quic_stream_at`

Finds the state-relative byte offset of an existing stream slot.

### Signature

```
quic_stream_at(table_offset, index, slot_offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table_offset` | input | Aligned little-endian u64 at `ST_STREAM_OFF` in the well-formed state |
| `index` | input | Aligned little-endian u64 below the configured stream-slot count |
| `slot_offset` | output | Aligned little-endian u64 |

### Caller must

- Supply the stream table offset and an index below the configured count. The selected 352-byte slot must fit in the state.
- Establish the state layout and a positive stream count at most 1,048,576.
- Lend two readable words and an exclusive writable word disjoint from the state, inputs, code and callee stack.

### Function does

- Writes `table_offset + 352 * index` to the output word, preserves all other memory and returns status 0.

### Function never

- Changes the state or either input, retains a pointer or calls the OS.

### Limits

- Uses eight stack bytes on x86-64 for the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_at`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table_offset`, `index`, `slot_offset`.

### Reference

[Stream slot reference](../../lean/Reference/QuicStreamAt.lean).

### Proofs

[Linked `equal` statements and runtime premises](../formal/quic-stream-at.md).

## Function `quic_stream_index`

Finds the index of an existing stream slot from its state-relative byte offset.

### Signature

```
quic_stream_index(table_offset, slot_offset, index) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table_offset` | input | Aligned little-endian u64 at `ST_STREAM_OFF` in the well-formed state |
| `slot_offset` | input | Aligned little-endian u64 holding the state-relative offset of the start of a stream slot |
| `index` | output | Aligned little-endian u64 |

### Caller must

- Supply the stream table offset and the start of an existing slot at a multiple of 352 bytes from the table. Its index must be below the configured count.
- Establish the state layout and a positive stream count at most 1,048,576.
- Lend two readable words and an exclusive writable word disjoint from the state, inputs, code and callee stack.

### Function does

- Writes `(slot_offset - table_offset) / 352` to the output word, preserves all other memory and returns status 0.

### Function never

- Changes the state or either input, retains a pointer or calls the OS.

### Limits

- Uses eight stack bytes on x86-64 for the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_index`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table_offset`, `slot_offset`, `index`.

### Reference

[Stream slot reference](../../lean/Reference/QuicStreamIndex.lean).

### Proofs

[Linked `equal` statements and runtime premises](../formal/quic-stream-index.md).

## Function `quic_alloc_slot`

Takes the first free connection or stream slot.

### Signature

```
quic_alloc_slot(table, count, stride, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | state | aligned slot array of `count × stride` bytes |
| `count` | input | u64 slot count |
| `stride` | input | u64 slot size |
| `offset` | output | u64 byte offset from the table base |

### Returns

- `QUIC_OK`: allocated a slot.
- `QUIC_BUFFER_TOO_SMALL`: all slots are occupied or the table is empty.

### Caller must

- Supply an exclusively borrowed table with a valid accessible extent and use stride 2520 for connection slots or 352 for stream slots.
- Supply aligned input and output words and keep both writable arguments disjoint from each other, the inputs, code and the callee stack.
- Keep memory and executable mappings stable for the call.

### Function does

- Treats any nonzero 32-bit word at slot offset 4 as occupied.
- In the first free slot, increments the 32-bit generation at offset 0 modulo 2³², writes 1 to the in-use word and zeroes every byte after it.
- Writes the selected slot's table-relative byte offset, including zero for the first slot.
- Preserves the entire table and output on failure.

### Function never

- Reads occupied slot bodies or writes any occupied slot.
- Branches on the generation or body bytes or uses them to select memory addresses.
- Makes an OS call.

### Limits

- Reads at most `count` in-use words and clears at most `stride - 8` bytes.
- Stack of its own: 8 bytes on x86-64 for the return address, zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_alloc_slot`, local to its object.
- Convention: the core ABI for each ISA.
- Argument order: `table`, `count`, `stride`, `offset`.

### Reference

- [Lean slot allocation reference](../../lean/Reference/QuicAllocSlot.lean).
- [ARM64 baseline equivalence](../../lean/Proofs/QuicAllocSlotARM64Baseline.lean) for Linux, macOS and Windows.
- [x86-64 baseline equivalence](../../lean/Proofs/QuicAllocSlotX86Baseline.lean) for Linux, macOS and Windows.
- [RISC-V baseline equivalence](../../lean/Proofs/QuicAllocSlotRISCV64Baseline.lean) for Linux.
- [Linked executable and replay evidence](../formal/quic-alloc-slot.md).

### Test vectors

- [Runtime fixture](../../tests/runner/alloc_slot.c) derives expected results from the pinned slot layout and the first-free selection rule. It covers both layouts, all free-slot patterns through six slots and six generation patterns.

### Proofs

The registered `equal` statements cover
[ARM64](../../lean/Expected/QuicAllocSlotARM64.lean),
[x86-64](../../lean/Expected/QuicAllocSlotX86.lean) and
[RV64](../../lean/Expected/QuicAllocSlotRISCV64.lean).
The checked runner supplies the linked entry and caller bytes for each profile.

## Function `quic_vlen`

Gives the bytes of the shortest variable-length integer of v: 1, 2, 4 or 8 (RFC 9000 section 16).

### Signature

```
quic_vlen(v, bytes) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `v` | input | aligned 8-byte little-endian unsigned integer below 2^62 |
| `bytes` | output | aligned 8-byte buffer |

### Returns

- `0`: the width was written.

### Caller must

- Supply readable and writable buffers with the extents and alignment above.
- Keep the output buffer disjoint from the input, code and callee stack.
- Supply a value below 2^62.
- Keep the input and return state stable and the output exclusive until return.
- Account for disclosure of the selected width through the control path and output.

### Function does

- Writes the shortest encoding width as an 8-byte little-endian unsigned integer.
- Leaves all memory outside the output buffer unchanged.

### Function never

- Calls another function, allocates, transfers ownership or starts pending work.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_vlen`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `v`, `bytes`.

### Proofs

The proof ID is `equal` at the L0 core boundary on each of the seven
development profiles. The [baseline record](../formal/quic-vlen.md) lists
the linked runner identities, premises and development evidence.

| Target | Theorem | Expected statement |
|---|---|---|
| Linux x86-64 | [`Quic.Vlen.X86_64.linux_equal`](../../lean/Proofs/QuicVlenX86Baseline.lean) | [`LinuxExpected`](../../lean/Expected/QuicVlenX86Baseline.lean) |
| Windows x86-64 | [`Quic.Vlen.X86_64.windows_equal`](../../lean/Proofs/QuicVlenX86Baseline.lean) | [`WindowsExpected`](../../lean/Expected/QuicVlenX86Baseline.lean) |
| macOS x86-64 | [`Quic.Vlen.X86_64.macos_equal`](../../lean/Proofs/QuicVlenX86Baseline.lean) | [`MacosExpected`](../../lean/Expected/QuicVlenX86Baseline.lean) |
| Linux ARM64 | [`Quic.Vlen.ARM64.linux_equal`](../../lean/Proofs/QuicVlenARM64Baseline.lean) | [`LinuxExpected`](../../lean/Expected/QuicVlenARM64Baseline.lean) |
| Windows ARM64 | [`Quic.Vlen.ARM64.windows_equal`](../../lean/Proofs/QuicVlenARM64Baseline.lean) | [`WindowsExpected`](../../lean/Expected/QuicVlenARM64Baseline.lean) |
| macOS ARM64 | [`Quic.Vlen.ARM64.macos_equal`](../../lean/Proofs/QuicVlenARM64Baseline.lean) | [`MacosExpected`](../../lean/Expected/QuicVlenARM64Baseline.lean) |
| Linux RV64GC | [`Quic.Vlen.RISCV64.linux_equal`](../../lean/Proofs/QuicVlenRVBaseline.lean) | [`LinuxExpected`](../../lean/Expected/QuicVlenRVBaseline.lean) |

## Function `quic_vput2`

Writes a 2-byte QUIC variable-length integer.

### Signature

```
quic_vput2(value, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | aligned 8-byte little-endian unsigned integer below 16384 |
| `out` | output | aligned 8-byte buffer |

### Returns

- `0`: the encoding was written.

### Caller must

- Supply readable and writable buffers with the extents and alignment above.
- Keep the output buffer disjoint from the input, code and callee stack.
- Supply a value below 16384.
- Establish the [target ABI, loader, memory and confidentiality premises](../formal/quic-vput2.md#entry-and-runtime-premises).

### Function does

- Writes the two-byte RFC 9000 section 16 encoding to the first two output bytes.
- Leaves the remaining six output bytes unchanged.

### Function never

- Makes an OS call.
- Reads the output's previous contents.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_vput2`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `out`.

### Reference

- [`Quic.Vput2.encode`](../../lean/Reference/QuicVput2.lean) adapts EthLib's [`encodeWithList`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean) at width 1 (two bytes).

### Proofs

The [baseline registration](../formal/quic-vput2.md) records the seven
target-qualified `equal` statements and exact development artifacts. The
baseline uses these scoped proof dependencies.

- `equal`, x86-64: scoped machine call matches the reference. Statement: [`Quic.Vput2.X86_64.EqualExpected`](../../lean/Requirements/QuicVput2X86_64Equal.lean).
- `equal`, ARM64: scoped machine call matches the reference. Statement: [`Quic.Vput2.ARM64.EqualExpected`](../../lean/Requirements/QuicVput2ARM64Equal.lean).
- `equal`, RISC-V 64: scoped machine call matches the reference. Statement: [`Quic.Vput2.RISCV64Entry.EqualExpected`](../../lean/Requirements/QuicVput2RISCV64Equal.lean).
- The [model boundaries](../models/quic-vput2.md) record the development evidence and remaining assumptions.

## Function `quic_vget`

Reads a variable-length integer (RFC 9000 section 16).

### Signature

```
quic_vget(wire, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `wire` | input | unvalidated wire bytes |
| `available` | input | little-endian u64 accessible byte count for `wire` |
| `out` | output | two little-endian u64 fields, consumed width at offset 0 and value at offset 8 |

### Caller must

- Provide 8-byte-aligned argument buffers and an independently established accessible extent for `wire`. The `available` buffer holds that extent. The writable 16-byte output is disjoint from both inputs, code and callee stack.
- Keep all borrowed buffers valid until return and protect them from conflicting accesses. Provide the core calling convention and target profile, including the physical argument locations and return continuation.
- For the public-width confidentiality boundary, establish that the accessible extent and, for a nonempty input, the two width-selector bits are public under the caller's policy. Whole-packet ciphertext length does not establish that an individual encrypted field's width is public. Keep decoded payload bits and caller copies confidential wherever the enclosing protocol requires it.

### Function does

- Returns status 0 and writes the consumed width and the decoded value on success. The accepted widths are 1, 2, 4 and 8 bytes, including wider encodings of a value. The enclosing parser governs field-specific encoding rules.
- Returns status 2 for a truncated encoding and leaves the output untouched. An empty extent is truncated without a wire read.
- Provides an architectural confidentiality boundary for public locations, extent and selector. Status and consumed width follow this public information. Payload bits flow to the decoded value and temporary registers. The caller controls exposure of the value and temporary storage.
- Direct parsers stage at most eight accessible bytes from the possibly unaligned cursor in their own aligned stack slots, then use the consumed width to advance the original cursor after success. Their confidentiality and declassification obligations require separate caller proofs.

### Function never

- Modifies either input, retains a pointer, calls another function, allocates storage, or performs OS or external operations.

### Limits

- The leaf uses 8 bytes on x86-64 including the return slot, and 0 bytes on ARM64 and RISC-V.
- The bound is 67 modeled instructions on x86-64, 58 on ARM64 and 62 on RISC-V.
- A nonempty extent at least as large as the selected width suffices. The output extent is fixed at 16 bytes.

### ABI

- Role: L0.
- Symbol: `quic_vget`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `wire`, `available`, `out`; status in the ABI integer return register.

### Reference

- [`Quic.Vget.reference`](../../lean/Reference/QuicVget.lean) adapts EthLib's [`decodeList`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean) to the ABI status and consumed width. The specification preserves the trailing bytes.
- [Verification scope and development evidence](../models/quic-vget.md).

### Proofs

- `equal` establishes reference decoding, the capacity result and byte-for-byte rollback, the modeled memory and ABI frame, and the public architectural observations under the entry premises.
- The [development baseline](../formal/quic-vget.md) records the exact linked builds, statement checks, replays and remaining deployment obligations.

| ISA | Profiles | Expected statement |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicVgetX86_64Baseline](../../lean/Expected/QuicVgetX86_64Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicVgetARM64Baseline](../../lean/Expected/QuicVgetARM64Baseline.lean) |
| RV64GC | Linux | [QuicVgetRISCV64Baseline](../../lean/Expected/QuicVgetRISCV64Baseline.lean) |

### Results

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | | | | |
| ARM64 | | | | |
| RISC-V | | | | |

## Function `quic_put16`

Writes 2 bytes big endian.

### Signature

```
quic_put16(v, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `v` | input | 8-byte unsigned little-endian integer |
| `out` | output | fixed-size 2-byte big-endian encoding |

### Returns

- `QUIC_OK`: the output was written.

### Caller must

- Provide an initialized, readable 8-byte input and a writable, non-executable 2-byte output, each starting at an 8-byte-aligned address. Both must be live, ordinary storage that cannot be asynchronously reclaimed or discarded until return; the previous output contents may be arbitrary.
- Keep the output disjoint from the input, code, constants, and callee stack, and keep both buffers valid through return.
- Supply the ABI stack and return address required by the target profile.
- Protect the buffers from concurrent conflicting access. The current TLS callers stage the input and output in disjoint slots of their own stack frames; the shell and platform must provide committed stack storage satisfying these conditions. Caller proofs for these sites are tracked separately.

### Function does

- Writes the low 16 bits of `v` as two bytes, most significant first.
- Returns `QUIC_OK` and preserves the registers required by the core ABI.
- Treats the input as potentially secret and permits disclosure of the two output bytes.

### Function never

- Makes an OS call.
- Reads the previous output contents or accesses memory outside its arguments and return stack.
- Branches or selects memory addresses based on the input value.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_put16`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `v`, `out`.

### Reference

- [`Quic.Put16.reference`](../../lean/Reference/QuicPut16.lean): the low two bytes of `v`, using [EthLib `ByteOrder.toBE` at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean). This is a value reference; it does not establish the callable interface or assembly correctness.

### Proof claims

- [`equal` registration for all seven OS/ISA core profiles](../formal/quic-put16.md#quic_put16-baseline-registration), with the target-qualified expected statements, linked development checks and open deployment and CI obligations.

## Function `quic_put24`

Writes 3 bytes big endian.

### Signature

```
quic_put24(v) -> status
Outputs: dst
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `v` | input | 8-byte little-endian u64 |
| `dst` | output | 3 bytes |

### Caller must

- Provide an 8-byte aligned, readable `v` and an 8-byte aligned `dst` with three writable bytes.
- Keep input, output and callee stack disjoint. Keep both buffers live through return and preserve exclusive output access against code aliases and pending accesses.
- Follow the target ABI, loader, memory and confidentiality premises in the [baseline registration](../formal/quic-put24.md#entry-and-runtime-premises).

### Function does

- Writes the low 24 bits of `v` to `dst` in big-endian order.
- Returns status `0`.

### Function never

- Calls another function, invokes the OS, or retains borrowed storage.
- Writes outside the three bytes at `dst`.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_put24`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `v`, `dst`.

### Reference

- [EthLib `ByteOrder.toBE` at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean), adapted to three bytes in [`Quic.Put24.encode`](../../lean/Reference/QuicPut24.lean).
- `Quic.Put24.encode_bytes` proves the reference expands to the low three bytes in big-endian order. It does not prove the assembly or its ABI.

### Proofs

| Proof ID | Target | Expected statement | Verified |
|---|---|---|---|
| `equal` | Linux x86-64 ELF core | [`Quic.Put24.X86_64.LinuxExpected`](../../lean/Expected/QuicPut24X86Baseline.lean) | |
| `equal` | Windows x86-64 PE core | [`Quic.Put24.X86_64.WindowsExpected`](../../lean/Expected/QuicPut24X86Baseline.lean) | |
| `equal` | macOS x86-64 Mach-O core | [`Quic.Put24.X86_64.MacosExpected`](../../lean/Expected/QuicPut24X86Baseline.lean) | |
| `equal` | Linux ARM64 ELF core | [`Quic.Put24.ARM64.LinuxExpected`](../../lean/Expected/QuicPut24ARM64Baseline.lean) | |
| `equal` | Windows ARM64 PE core | [`Quic.Put24.ARM64.WindowsExpected`](../../lean/Expected/QuicPut24ARM64Baseline.lean) | |
| `equal` | macOS ARM64 Mach-O core | [`Quic.Put24.ARM64.MacosExpected`](../../lean/Expected/QuicPut24ARM64Baseline.lean) | |
| `equal` | Linux RV64GC ELF core | [`Quic.Put24.RISCV64Entry.LinuxExpected`](../../lean/Expected/QuicPut24RVBaseline.lean) | |

The [baseline registration](../formal/quic-put24.md) records the theorem
names, exact runner identities, development replay and open runtime premises.

## Function `quic_get24`

Reads 3 bytes big endian.

### Signature

```
quic_get24(p, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | 3 bytes |
| `out` | output | 8-byte unsigned integer, little endian |

### Returns

- `0`: The value was written.

### Caller must

- Provide three readable bytes at `p` and eight writable bytes at `out`.
- Align both buffers to 8 bytes and keep `out` disjoint from `p`, code and the callee's stack, including through physical aliases.
- Keep the input stable and hold exclusive access to the output through return. Supply the platform's core calling convention and a valid continuation.
- Apply the caller's confidentiality policy to preparation, invocation timing and use of the decoded value.

### Function does

- Interpret the bytes at `p` in big-endian order and write the resulting value to `out`.

### Function never

- Makes calls, allocates, releases resources or leaves an access pending after return.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_get24`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `p`, `out`.

### Reference

- [EthLib `ByteOrder.ofBE` at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) defines the byte interpretation; the [local adapter](../../lean/Reference/QuicGet24.lean) selects three bytes and proves their positional value and range.

### Proof claims

- [`equal` baseline and expected Lean statements for the seven core profiles](../formal/quic-get24.md).

## Type `Config`

The input of `quic_init`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value: at least 192 |
| 8 | `version` | u64 | `QUIC_VERSION` |
| 16 | `key_type` | u64 | `QUIC_KEY_ED25519` or `QUIC_KEY_SECP256K1` |
| 24 | `key` | 32 bytes | The host private key |
| 56 | `conns` | u64 | Connection slots: 1 to 65535 |
| 64 | `streams` | u64 | Stream slots: 1 to 2^20 |
| 72 | `heap` | u64 | Heap bytes: a power of two from 2^16 to 2^40 |
| 80 | `idle` | u64 | max_idle_timeout in ms, below 2^40; 0: no limit of ours |
| 88 | `handshake` | u64 | The handshake must end within this, in ms: 1 to 2^40 - 1 |
| 96 | `keep_alive` | u64 | A PING after this quiet time, in ms, below 2^40; 0: none |
| 104 | `max_data` | u64 | initial_max_data, below 2^60 |
| 112 | `stream_data` | u64 | initial_max_stream_data_bidi_local and _remote, below 2^60 |
| 120 | `max_streams` | u64 | initial_max_streams_bidi, below 2^60 |
| 128 | `stream_queue` | u64 | Bytes a stream may hold unacknowledged: at least 1 |
| 136 | `flags` | u64 | `QUIC_CFG_ACCEPT` or 0 |
| 144 | `sent` | u64 | Sent packet records of a connection: 16 to 65536 |
| 152 | `seed` | 32 bytes | Random bytes for the first keys |
| 184 | `key_update` | u64 | Packets we send in one key phase, below 2^23; 0: 1000000 |


## Type `Tick`

The time and entropy of a step.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `now` | u64 | Monotonic time in microseconds |
| 8 | `unix` | u64 | Unix time in seconds |
| 16 | `entropy` | 32 bytes | Random bytes, mixed into the generator |


## Type `Address`

An IPv4 or IPv6 address and UDP port.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `family` | u64 | 4 or 6 |
| 8 | `port` | u64 | Below 65536 |
| 16 | `ip` | 16 bytes | Network order; IPv4 in the first 4 |


## Type `ByteList`

A counted list of bytes (ARCHITECTURE.md section 6).

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value |
| 8 | `offset` | u64 | Where the bytes start: at least 24 |
| 16 | `count` | u64 | Bytes in the list |

### Rules

- The bytes lie inside `size`.


## Type `StepResult`

The output of `quic_step`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `handled` | u64 | Events handled, from the first |


## Type `Handle`

A connection or stream of the node.

### Rules

- Bits 0 to 31: the slot index; bits 32 to 63: the generation of the slot.
- A handle goes stale when its slot is freed; events with a stale handle do nothing.
- Handle 0 names nothing.


## Type `Event`

An input of `quic_step`: a size, a kind, then the fields of the kind.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |

### Rules

- Kinds: DATAGRAM 1, DIAL 2, OPEN_STREAM 3, STREAM_WRITE 4, STREAM_CLOSE 5, STREAM_RESET 6, CLOSE 7.


## Type `DatagramEvent`

Kind DATAGRAM: a UDP datagram arrived.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `socket` | u64 | The socket ID it came on |
| 24 | `addr` | [`Address`](#type-address) | Where it came from |
| 56 | `count` | u64 | Bytes of the datagram, below 65536 |
| 64 | `data` | count bytes | The datagram |


## Type `DialEvent`

Kind DIAL: connect to a peer.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `tag` | u64 | Comes back in CONNECTED or DIAL_FAILED |
| 24 | `socket` | u64 | The socket ID to use |
| 32 | `addr` | [`Address`](#type-address) | The peer |
| 64 | `peer_len` | u64 | Bytes of the peer ID: at most 48 |
| 72 | `peer` | 48 bytes | The peer ID to expect, a multihash |

### Rules

- Size: 120 bytes.
- A peer whose host key gives another peer ID fails with `QUIC_ERR_PEER_ID`.


## Type `OpenStreamEvent`

Kind OPEN_STREAM: open a bidirectional stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `conn` | u64 | The connection handle |
| 24 | `tag` | u64 | Comes back in STREAM_OPENED |

### Rules

- Size: 32 bytes.
- STREAM_OPENED answers it; its stream handle is 0 when no slot was free or the connection is gone.


## Type `StreamWriteEvent`

Kind STREAM_WRITE: bytes for a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |
| 24 | `count` | u64 | Bytes to send |
| 32 | `data` | count bytes | The bytes |

### Rules

- Reset with code 0 if a nonempty write would take the stream offset past 2^62 − 1, the send queue past `stream_queue` or the allocation past available heap capacity.
- A stream the application closed or reset ignores it.


## Type `StreamCloseEvent`

Kind STREAM_CLOSE: no more bytes on a stream; a FIN follows the queue.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |

### Rules

- Size: 24 bytes.


## Type `StreamResetEvent`

Kind STREAM_RESET: reset a stream both ways.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |
| 24 | `code` | u64 | The application error code, below 2^62 |

### Rules

- Size: 32 bytes.
- RESET_STREAM and STOP_SENDING go out with the code.


## Type `CloseEvent`

Kind CLOSE: close a connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `conn` | u64 | The connection handle |
| 24 | `code` | u64 | The application error code, below 2^62 |

### Rules

- Size: 32 bytes.
- CLOSED with `QUIC_ERR_LOCAL` follows.


## Type `Action`

An output of `quic_step`: a size, a kind, then the fields of the kind.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |

### Rules

- Kinds: SEND 1, WAKEUP 2, CONNECTED 3, DIAL_FAILED 4, CLOSED 5, STREAM_OPENED 6, STREAM_DATA 7, STREAM_FIN 8, STREAM_RESET 9, STREAM_ACKED 10.
- For each connection: CONNECTED first, then its stream actions, then CLOSED.
- For each stream: STREAM_OPENED first, then STREAM_DATA in order, then STREAM_FIN or STREAM_RESET.
- STREAM_ACKED of a stream comes after its STREAM_OPENED.


## Type `SendAction`

Kind SEND: a UDP datagram to send.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `socket` | u64 | The socket ID |
| 24 | `addr` | [`Address`](#type-address) | The peer |
| 56 | `count` | u64 | Bytes of the datagram |
| 64 | `data` | count bytes | The datagram |

### Rules

- A datagram that is lost is sent again by the protocol, so the shell may drop it.


## Type `WakeupAction`

Kind WAKEUP: when the next step is due.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `time` | u64 | Monotonic microseconds |

### Rules

- Size: 24 bytes.
- Every step ends with exactly one.


## Type `ConnectedAction`

Kind CONNECTED: a connection is up.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `conn` | u64 | The connection handle |
| 24 | `tag` | u64 | The tag of the DIAL; 0 inbound |
| 32 | `direction` | u64 | 0 inbound, 1 outbound |
| 40 | `socket` | u64 | The socket ID |
| 48 | `addr` | [`Address`](#type-address) | The peer |
| 80 | `key_len` | u64 | Bytes of the key |
| 88 | `key` | 128 bytes | The PublicKey protobuf of the peer host key |

### Rules

- Size: 216 bytes.


## Type `DialFailedAction`

Kind DIAL_FAILED: a DIAL ended without a connection.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 24 | `tag` | u64 | The tag of the DIAL |
| 32 | `reason` | u64 | A `QUIC_ERR_*` value |
| 40 | `error` | u64 | The QUIC error code |

### Rules

- Size: 48 bytes.


## Type `ClosedAction`

Kind CLOSED: a connection is over.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `conn` | u64 | The connection handle |
| 24 | `tag` | u64 | The tag of the DIAL; 0 inbound |
| 32 | `reason` | u64 | A `QUIC_ERR_*` value |
| 40 | `error` | u64 | The QUIC error code |

### Rules

- Size: 48 bytes.


## Type `StreamOpenedAction`

Kind STREAM_OPENED: a stream is open.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle; 0 when OPEN_STREAM failed |
| 24 | `conn` | u64 | The connection handle |
| 32 | `tag` | u64 | The tag of OPEN_STREAM; 0 for a stream of the peer |

### Rules

- Size: 40 bytes.


## Type `StreamDataAction`

Kind STREAM_DATA: bytes of a stream, in order.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |
| 24 | `count` | u64 | Bytes |
| 32 | `data` | count bytes | The bytes |


## Type `StreamFinAction`

Kind STREAM_FIN: the peer sends no more on a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |

### Rules

- Size: 24 bytes.


## Type `StreamResetAction`

Kind STREAM_RESET: the peer reset a stream, or stopped our side.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |
| 24 | `code` | u64 | The application error code |

### Rules

- Size: 32 bytes.


## Type `StreamAckedAction`

Kind STREAM_ACKED: the peer acknowledged bytes of a stream.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value, a multiple of 8 |
| 8 | `kind` | u64 | The kind |
| 16 | `stream` | u64 | The stream handle |
| 24 | `count` | u64 | Bytes acknowledged since the last STREAM_ACKED of the stream |

### Rules

- Size: 32 bytes.
- The bytes count from the start of the stream with no gap: after STREAM_ACKED, the application knows how many of the bytes it wrote the peer has.
- The counts of a stream add up to at most the bytes written to it.


## Test vectors

- Scenarios
  - File: [tests/runner/runner.c](../../tests/runner/runner.c): 12 scenarios; their digests must be equal on every ISA.

- Layout capacity and field boundaries
  - File: [assembly vectors](../../tests/verification/quic_layout_vectors.c) and [Lean vectors](../../tests/runner/lean/QuicLayoutVectors.lean).
  - Expected results come from the configuration rules, fixed state and slot sizes, and heap alignment. The same 13,938 cases exercise both valid endpoint configurations, each config word and every extent pair up to the required input and output sizes.


## Results

<!-- CI generates the tick table for each function here. -->

### `quic_state_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `quic_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_step`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_layout`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_check_addr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_check_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_event`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_dial`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_connections`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_conn_timers`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_conn_tell`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_conn_deadline`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_zero`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_equal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_heap_alloc`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_heap_free`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_heap_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_random`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_reseed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_action`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_room`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_wake_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_handle`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_at`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_index`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_alloc_slot`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_vlen`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_vput2`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_vget`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_put16`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_put24`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_get24`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |
