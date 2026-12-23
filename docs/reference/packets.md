# Packets and frames

Packets and frames, sent and received.

## Contents

### Functions

- [`quic_initial_install`](#function-quic_initial_install): installs the Initial keys of a connection.
- [`quic_cid_put`](#function-quic_cid_put): stores a connection ID.
- [`quic_on_datagram`](#function-quic_on_datagram): handles a received datagram.
- [`quic_accept`](#function-quic_accept): accepts a new server connection.
- [`quic_send_vn`](#function-quic_send_vn): sends Version Negotiation.
- [`quic_on_vn`](#function-quic_on_vn): handles Version Negotiation.
- [`quic_on_retry`](#function-quic_on_retry): handles a Retry.
- [`quic_packet_in`](#function-quic_packet_in): handles one packet.
- [`quic_try_open`](#function-quic_try_open): tries to open the packet being read.
- [`quic_frames`](#function-quic_frames): handles the frames of a packet.
- [`quic_vput`](#function-quic_vput): writes a shortest-form varint.
- [`quic_v2`](#function-quic_v2): reads two varints.
- [`quic_v3`](#function-quic_v3): reads three varints.
- [`quic_frame_ack`](#function-quic_frame_ack): handles an ACK frame.
- [`quic_frame_stream`](#function-quic_frame_stream): handles a STREAM frame.
- [`quic_frame_close`](#function-quic_frame_close): handles a CONNECTION_CLOSE frame.
- [`quic_frame_new_cid`](#function-quic_frame_new_cid): handles a NEW_CONNECTION_ID frame.
- [`quic_on_crypto`](#function-quic_on_crypto): handles CRYPTO data.
- [`quic_crx_touches`](#function-quic_crx_touches): tells whether a range touches received CRYPTO data.
- [`quic_conn_output`](#function-quic_conn_output): sends the datagrams of a connection.
- [`quic_datagram`](#function-quic_datagram): builds a datagram.
- [`quic_packet_finish`](#function-quic_packet_finish): protects and records a built packet.
- [`quic_packet_build`](#function-quic_packet_build): builds one packet.
- [`quic_may_elicit`](#function-quic_may_elicit): tells whether an ack-eliciting frame may go in the packet.
- [`quic_elicit`](#function-quic_elicit): marks the packet ack-eliciting and in flight.
- [`quic_add_ref`](#function-quic_add_ref): adds a frame ref to the packet.
- [`quic_frames_out`](#function-quic_frames_out): writes the frames of a packet.
- [`quic_ack_frame`](#function-quic_ack_frame): writes an ACK frame.
- [`quic_app_pending`](#function-quic_app_pending): queries Application frame eligibility.
- [`quic_app_frames`](#function-quic_app_frames): writes the Application frames other than ACK, CRYPTO and PING.
- [`quic_stream_out`](#function-quic_stream_out): writes the frames of one stream.
- [`quic_stream_ref`](#function-quic_stream_ref): adds a frame ref of the stream.
- [`quic_stream_frame`](#function-quic_stream_frame): writes one STREAM frame.
- [`quic_stream_read`](#function-quic_stream_read): copies queued bytes of a stream.

## Spec

- Document: [RFC 9000](https://www.rfc-editor.org/rfc/rfc9000).
- Section: 6 (version negotiation), 12 (packets and frames), 13 (packetization), 14 (datagram size), 16 (variable-length integers), 17 (packet formats), 19 (frame types).

## Function `quic_initial_install`

Installs the Initial keys of a connection.

### Signature

```
quic_initial_install(dcid)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dcid` | input | [`ConnectionId`](packet-protection.md#type-connectionid) |

### Caller must

- Supply a connection aligned to eight bytes with role 0 or 1 and a readable, eight-byte-aligned 32-byte ID record with length 0 through 20. The record may be at connection +104 or +232, or separate from the connection.
- Meet the [memory and stack conditions](../formal/quic-initial-install.md). Keep the input stable and the destination exclusive until return.
- Treat addresses, length and role as public. Protect the ID bytes, keys and stack residue.

### Function does

- Derives the client and server Initial records from the first 0 through 20 bytes of the connection ID.
- Writes the peer's 48-byte record at connection +616 and the local record at +664. Role 0 is the client and role 1 is the server.
- Sets the low two bits of the 64-bit flags at connection +344, preserving all other bits.
- Returns without a status value.

### Function never

- Writes outside the two key records, the flag word and its stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- Stack of its own: 208 bytes on x86-64 (return address included), 208 bytes on ARM64, 224 bytes on RISC-V.
- Including callees, the stack bounds are 2144 bytes on x86-64, 2112 bytes on ARM64 and 2272 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicInitialInstall.lean) specifies both records and the resulting flag word.

### Proofs

- The [`equal` proof](../formal/quic-initial-install.md) covers both roles, the core ABI and paired traces. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicInitialInstallX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicInitialInstallARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicInitialInstallRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_initial_install`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `dcid`.

## Function `quic_cid_put`

Stores a connection ID in its fixed-size internal record.

### Signature

```
quic_cid_put(p, n, cid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | Pointer to an eight-byte-aligned buffer containing the connection ID bytes in wire order. |
| `n` | input | Pointer to an eight-byte-aligned little-endian u64 length from 0 through 20. |
| `cid` | output | Pointer to an eight-byte-aligned 32-byte [`ConnectionId`](packet-protection.md#type-connectionid) record. |

### Returns

- Status zero for every call satisfying the caller requirements.

### Caller must

- Validate the length before calling and keep the count word and an independently established extent of at least `*n` initialized source bytes readable and stable through return. A zero length requires no readable source bytes.
- Stage bytes from a packet cursor in a dedicated aligned caller stack slot. Copy only the validated wire extent and clear the slot after return.
- Grant an exclusive write loan for the full destination record, disjoint from the source extent, count word, executable code, and ABI stack and return storage. Use valid, nonwrapping ordinary RAM extents and prevent interfering accesses until the loan returns.
- Supply the target core ABI entry state and its valid return continuation. For RV64GC, the memory mappings must also satisfy the ordinary RAM and physical separation conditions in the proof record.

### Function does

- Stores the length at offsets 0 through 7, copies the source bytes in wire order starting at offset 8, and fills the rest of the 32-byte record with zeroes.
- Returns to the caller with the destination loan complete and the core ABI's preserved state intact. The caller controls publication of the resulting record.

### Function never

- Reads beyond the count word or the source extent, apart from the x86-64 return-word read and the target's instruction fetches.
- Writes outside the destination record, retains a borrowed address, or makes an OS call.
- Uses connection ID byte values to select instruction or data addresses or access widths. The architectural trace depends on public entry data, including length and addresses. The output intentionally discloses the length and source bytes to the destination owner.

### Limits

- Uses no stack frame. The x86-64 return consumes the existing eight-byte return word. ARM64 and RV64GC return through their link registers.

### ABI

- Role: L0. The symbol `quic_cid_put` is local to its object.
- Uses the core ABI for each ISA. Pass `p`, `n`, and `cid` in RDI, RSI, and RDX on x86-64, X0, X1, and X2 on ARM64, or A0, A1, and A2 on RV64GC. Status returns in RAX, X0, or A0, respectively.

### Proofs

- `equal` covers the linked routine from ABI entry through return, including the ETHLIB reference output, the destination write footprint, and the public architectural trace. [Expected statements](../../lean/Expected/QuicCidPutLinked.lean) · [Development proof record](../formal/quic-cid-put.md)

## Function `quic_on_datagram`

Processes a received UDP datagram and rearms recovery when the credited server can resume sending. [RFC 9000 §12.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-12.2) · [RFC 9002 Appendix A.6](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.6) · [RFC 9002 Appendix A.8](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.8)

### Signature

```
quic_on_datagram(state, event, scratch, actions) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Initialized node state through `ST_SIZE` bytes. |
| `event` | input | [`DatagramEvent`](node.md#type-datagramevent) through `QUIC_EV_SIZE` bytes. |
| `scratch` | scratch | Step scratch with the total allocation size at offset 0. |
| `actions` | output | The active step action byte list, with the prepared header and existing append count. |

### Returns

- `QUIC_OK` for completed handling, including packet drops.
- `QUIC_BUFFER_TOO_SMALL` when the scratch size is below 14336. This exits before any state, scratch or action write.

### Caller must

- Supply four disjoint eight-byte-aligned buffers with established extents. The event has passed the step's event validation, including the 64-byte fixed header, the payload fitting within the event, and a payload count at most 65535.
- Use the serialized event phase of `quic_step`. The state contains valid initialized connection slots, stream and heap parts, and the step timestamp `ST_NOW`.
- Supply initialized action list append metadata and the step's wakeup reserve. Event dispatch requires at least 256 action bytes beyond that reserve before calling the receiver.
- Keep the selected connection's existing cumulative `C_RX_BYTES` plus the event payload count within unsigned 64 bits. `C_RX_BYTES` and `C_TX_BYTES` are unsigned 64-bit byte counts, and both amplified credit expressions are evaluated at widened precision.

### Function does

- Processes long-header packets in order. A short header consumes the rest of the datagram. Connection identification, Initial acceptance, unsupported versions, Retry, and packet drops use the existing receiver rules.
- Credits the entire datagram once to the first attributable connection. Datagrams without a match contribute no credit.
- Captures the credited connection's server amplification status before processing packets. If an unvalidated server had `3 * received < sent + 1200` and remains below `CS_CLOSING`, it rearms through `quic_set_loss_timer(conn, &state.ST_NOW)` after crediting the datagram when the address became validated or `3 * received >= sent + 1200`.
- Uses the setter's earliest loss deadline before PTO. After event dispatch, the normal timer sweep checks the resulting deadline at the same `ST_NOW`, after the closing, handshake and idle gates. That sweep owns expiry, so an overdue deadline is handled once in the receiving step.

### Effects and limits

- Receives into the caller's existing state and queues provisional actions in the existing action list. It makes no OS call and retains no borrowed address after the step.
- Stack of its own includes the aligned DCID and CID staging buffers and totals 288 bytes on x86-64 (including the return address), 288 bytes on ARM64, and 304 bytes on RISC-V. The enclosing step uses the runner's 16384-byte stack limit.

### ABI

- Role: L0.
- Symbol: `quic_on_datagram`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `event`, `scratch`, `actions`.

### Reference and proofs

- The local RFC reference covers credit attribution and the blocked-to-usable transition. Existing wire varint parsing uses the repository's adapter for the pinned ETHLIB QUIC varint. [Lean reference](../../lean/Reference/QuicOnDatagram.lean) · [ETHLIB at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean)
- The checked reference and arithmetic lemmas cover the transition and widening. The checked ARM64 fetched-call lemma establishes the argument registers and target at the setter boundary. Full receiver equality requires verified semantics for the reachable packet processing and recovery callees. [Candidate-independent specification](../../lean/Expected/QuicOnDatagram.lean) · [Arithmetic proofs](../../lean/Proofs/QuicOnDatagram.lean) · [ARM64 timer call proof](../../lean/Proofs/QuicOnDatagramARM64Retiming.lean)

### Test vectors

- The `amplification_resume` runner scenario drives `quic_step` with a real Initial flight and tests exact and widened credit, insufficient credit, an already eligible connection, a client, an unmatched destination, a prior loss time, one overdue probe, and protected Handshake validation. [Runner fixture](../../tests/runner/runner.c)

## Function `quic_accept`

Accepts a new server connection.

### Signature

```
quic_accept(header) -> conn
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | input | the header fields of `quic_on_datagram` |

### Function does

- Requires a node that accepts, a datagram of at least 1200 bytes, a Destination Connection ID of at least 8 bytes, and a free slot.
- Returns the new connection, or 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (including the return address), 144 bytes on ARM64, and 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_accept`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- ARM64 and RISC-V read the event in x23 or s5; x86-64 takes it as a second argument.
- Argument order: `header`.

## Function `quic_send_vn`

Sends a Version Negotiation packet back to a client that offered another version (RFC 9000 section 6.1).

### Signature

```
quic_send_vn(header)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `header` | input | the header fields of `quic_on_datagram` |

### Caller must

- Provide a 32-byte header with destination and source ID pointers and lengths.
  Each ID spans at most 20 readable bytes. Either ID may be empty.
- Provide the socket and peer address in the event, the action list pointer in
  scratch, and the node's 32-byte random key and writable 64-bit counter.
- Align the header, event, scratch, node and list to eight bytes. Set the list
  data offset to 24 and its used length to a multiple of eight that fits after
  the header. Provide the declared list extent for reads and writes.
- Keep the input bytes separate from the stack, counter writes and action
  list. Keep the node, list, stack and executable images disjoint. Meet the
  platform memory and return-address conditions in the linked proof.

### Function does

- Requests one SEND action of size `roundUp8(64 + 11 + DCID length + SCID length)`.
- On success copies the socket and peer address, draws one byte, sets its high
  bit and writes the zero version. The packet uses the incoming source ID as
  its destination and the incoming destination ID as its source. It lists
  version 1 only. The draw increments the counter modulo 2^64.
- If the list has too little space, leaves the list and counter unchanged.

### Function never

- Makes an OS call or draws random bytes after a failed reservation.

### Limits

- Its own stack takes 144 bytes on x86-64 including the incoming return word,
  144 bytes on ARM64 and 160 bytes on RISC-V.
- With nested calls, reserve 856 bytes below the x86-64 entry stack pointer
  plus its incoming return word, 768 bytes on ARM64 and 864 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicSendVN.lean) defines the
  packet and queue updates. The [`equal` proof](../formal/quic-send-vn.md)
  covers both capacity outcomes, the full appended bytes, restored registers
  and execution traces for two runs with the same public layout.

### ABI

- Role: L0.
- Symbol: `quic_send_vn`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- ARM64 and RISC-V read the event in x23 or s5; x86-64 takes it as a second argument.
- Argument order: `header`.

## Function `quic_on_vn`

Handles Version Negotiation for a QUIC v1 client. [RFC 9000 §6.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-6.2) and [§17.2.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-17.2.1)

### Signature

```
quic_on_vn(datagram, conn, extent) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `datagram` | input | Eight-byte-aligned datagram slice containing the complete Supported Version field in network byte order. |
| `conn` | state | Eight-byte-aligned `C_SIZE` connection record. |
| `extent` | input | Eight-byte-aligned pair of little-endian u64 words giving the field's byte count at offset 0 and its byte offset within `datagram` at offset 8. |

### Returns

- `QUIC_OK` for both ignored packets and completed dial abandonment.

### Caller must

- Parse the invariant header, identify a Version Negotiation packet and route its destination connection ID to `conn`.
- Establish the actual accessible datagram extent from the validated enclosing event. The field's offset is at most seven and its byte count fits within that extent after the offset.
- Provide readable input buffers and an initialized writable connection record.
- Keep the buffers and executable code disjoint, with no address wrapping.

### Function does

- Ignores the list on a server or outside the client handshake, including after a processed Retry or protected packet.
- Ignores empty lists, lists with trailing partial versions and lists advertising version 1.
- Abandons an eligible dial on a nonempty list of complete versions that omit version 1.
- Sets the abandoned connection to draining, sets `CF_GONE`, clears `CF_CLOSE_FRAME`, clears the peer error and records `QUIC_ERR_VERSION`.
- Clears the PTO count, loss and keepalive timers and sets the draining deadline to zero for immediate retirement.

### Function never

- Reads datagram bytes outside the Supported Version field.
- Changes state for ignored inputs.
- Modifies any other connection field.
- Sends a packet or makes an OS call.

### Limits

- Examines at most one 32-bit version per four input bytes.
- Uses at most `42 + 12 * listBytes / 4` modeled instructions. The leaf uses only the eight-byte return address on x86-64 as stack space.

### ABI

- Role: L0.
- Symbol `quic_on_vn`, local to its object.
- Core ABI from ARCHITECTURE.md section 6.
- Argument order `datagram`, `conn`, `extent`.

### Reference

- [Lean reference](../../lean/Reference/QuicOnVN.lean).
- [EthLib version-list decoder at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Packet.lean).

### Proofs

- `equal` covers fetched alignment, reference equality, the ABI frame, the memory footprint and public observations on Linux, macOS and Windows for x86-64 and ARM64 and on Linux for RV64. [x86-64 expected statements](../../lean/Expected/QuicOnVNX86Aligned.lean) · [ARM64 expected statements](../../lean/Expected/QuicOnVNARM64Aligned.lean) · [RV64 expected statement](../../lean/Expected/QuicOnVNRISCV64Aligned.lean) · [Replay evidence](../formal/quic-on-vn.md)

## Function `quic_on_retry`

Handles a Retry for a client before any other packet of the server, once (RFC 9000 section 17.2.5).

### Signature

```
quic_on_retry(packet, n, scid, scid_len)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `packet` | input | `n` bytes |
| `n` | input | u64 |
| `scid` | input | `scid_len` bytes |
| `scid_len` | input | u64 |

### Function does

- Checks the integrity tag.
- Takes the connection ID of the server and the token.
- Changes the Initial keys and sends the ClientHello again.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 288 bytes on x86-64 (including the return address), 288 bytes on ARM64, and 304 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_retry`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `packet`, `n`, `scid`, `scid_len`.

## Function `quic_packet_in`

Handles one packet.

### Signature

```
quic_packet_in(conn, space, packet, pn_offset, n)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | input | a connection slot |
| `space` | input | u64: 0 Initial, 1 Handshake, 2 Application |
| `packet` | input | `n` bytes |
| `pn_offset` | input | u64 |
| `n` | input | u64 |

### Function does

- Opens it with the keys of its space, or the next or previous key phase for a 1-RTT packet.
- Checks the reserved bits.
- Records its packet number and handles its frames.
- Drops a packet that does not open; a 1-RTT one may be a stateless reset.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_packet_in`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- Argument order: `conn`, `space`, `packet`, `pn_offset`, `n`.

## Function `quic_try_open`

Tries to open the packet being read.

### Signature

```
quic_try_open(keys) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | [`PacketKeys`](packet-protection.md#type-packetkeys) |

### Function does

- Copies the packet to the packet buffer of the scratch and opens it there with quic_unprotect, then quic_open; the result in the scratch.
- Returns 0, or the error.
- When quic_unprotect gives `QUIC_OK`, the packet buffer then holds the packet without header protection, which the caller reads for the key phase.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_try_open`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10.
- ARM64 and RISC-V read the packet in x21 or s3, the packet number offset in x22 or s4, the length in x23 or s5 and the space record in x24 or s6.
- x86-64 takes the length and the space record as the arguments rsi and rdx, and reads the packet in r12 and the packet number offset in r13.
- Argument order: `keys`.

## Function `quic_frames`

Handles the frames of a packet in order (RFC 9000 section 19).

### Signature

```
quic_frames(p, n, space) -> (result, eliciting)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | `n` bytes |
| `n` | input | u64 |
| `space` | input | u64: 0 Initial, 1 Handshake, 2 Application |

### Function does

- Takes PADDING, PING, ACK, CRYPTO and CONNECTION_CLOSE only in Initial and Handshake packets (RFC 9000 section 12.4).
- Rejects a nonminimal CONNECTION_CLOSE type with a protocol error before passing the frame to `quic_frame_close`.
- Returns 0, -1 after a CONNECTION_CLOSE, or the error code; and 1 when the packet is ack-eliciting.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_frames`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- It returns two values: x0, rax or a0, then x1, rdx or a1.
- Argument order: `p`, `n`, `space`.

## Function `quic_vput`

Writes the shortest QUIC variable-length integer.

### Signature

```
quic_vput(value, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | aligned 8-byte little-endian unsigned integer below 2^62 |
| `available` | input | aligned 8-byte little-endian unsigned wire-capacity limit |
| `out` | output | aligned 16-byte result |

### Returns

- `0` when the encoding fits.
- `QUIC_BUFFER_TOO_SMALL` (`1`) when `available` is below the encoding width.

### Caller must

- Supply both readable inputs and the writable output with the full stated extents and 8-byte alignment.
- Keep the output disjoint from both inputs, code, constants and the callee stack.
- Supply a value below 2^62.
- Establish the [target ABI, loader and memory premises](../formal/quic-vput.md#entry-and-runtime-premises).
- Treat the capacity, addresses and encoding width as public. Protect confidential payload bits and stage, invoke and use the result according to that policy.

### Function does

- Writes the selected width as a little-endian u64 at output offset 0 on success.
- Writes exactly 1, 2, 4 or 8 RFC 9000 wire bytes starting at output offset 8 on success.
- Preserves the unused suffix of the result on success.
- Preserves the entire output when returning `QUIC_BUFFER_TOO_SMALL`.
- Selects branches and data-access addresses using the public width and capacity. The width reveals the corresponding RFC 9000 value range.

### Function never

- Reads pre-call output bytes.
- Retains a pointer or makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return slot, and 0 bytes on ARM64 and RISC-V.
- At most 59 modeled instructions on x86-64 and 62 on ARM64 and RISC-V.
- The output extent is fixed. An available capacity of at least 8 covers every valid value.
- The legacy packet and TLS builders stage a capacity of 8 in an aligned stack slot, check status, and copy precisely the returned prefix to their reserved wire space. Their destination can be byte-aligned. An unexpected staging status is an internal contract violation.

### ABI

- Role: L0.
- Symbol: `quic_vput`, local to its object.
- Convention: the core ABI for each ISA.
- Argument order: `value`, `available`, `out`.

### Reference

- [`Quic.Vput.result`](../../lean/Reference/QuicVput.lean) applies the capacity check to the shortest encoding from pinned [EthLib `encodeList`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean).

### Proofs

- `equal` establishes the shortest reference encoding, sufficient-capacity
  result, rollback, modeled memory and calling bounds, and public trace
  and timing properties under the registered entry premises.
- The [development baseline](../formal/quic-vput.md) records the seven
  replayed claims for the exact linked runners.

| ISA | Profiles | Expected statement |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicVputX86_64Baseline](../../lean/Expected/QuicVputX86_64Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicVputARM64Baseline](../../lean/Expected/QuicVputARM64Baseline.lean) |
| RV64GC | Linux | [QuicVputRISCV64Baseline](../../lean/Expected/QuicVputRISCV64Baseline.lean) |

### Results

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | | | | |
| ARM64 | | | | |
| RISC-V | | | | |

## Function `quic_v2`

Reads two consecutive RFC 9000 variable-length integers.

### Signature

```
quic_v2(wire, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `wire` | input | unvalidated packet bytes |
| `available` | input | little-endian u64 independently established accessible byte count for `wire` |
| `out` | output | three little-endian u64 fields: first value at offset 0, second value at offset 8, consumed bytes at offset 16 |

### Returns

- `0` when both encodings fit the supplied extent.
- `2` when the supplied extent truncates either encoding.

### Caller must

- Provide 8-byte-aligned arguments and a readable wire extent whose one-past address is representable without wrapping. A zero extent permits an inaccessible wire pointer.
- Provide a writable 24-byte output disjoint from both inputs, code and callee stack. Keep the input buffers disjoint from the callee stack and maintain the validity and permissions of the borrowed regions through return.
- Supply the core ABI, the target execution profile, a valid return continuation and committed stack headroom. Prevent conflicting accesses to the borrowed buffers.
- For the architectural confidentiality boundary, classify argument and code locations, accessible extent, and each reached width selector as public. Classify payload bits and other wire bytes under the enclosing protocol. Protect decoded values, private stack and caller-clobbered registers accordingly.

### Function does

- Accepts all combinations of widths 1, 2, 4 and 8, including non-minimal encodings.
- Computes the second cursor using the first consumed width. Copies at most eight bytes at the second cursor to an aligned temporary input.
- Publishes both values and their combined width on success. An empty extent causes no wire read. A truncated encoding leaves the whole output unchanged.
- Uses the public extent and reached width selectors to determine architectural branches, accessed addresses and status. The caller controls invocation timing and subsequent value exposure.

### Function never

- Accesses beyond the supplied wire extent, modifies either input, retains a pointer, allocates storage outside its stack or performs an external action.

### Limits

- Stack including nested calls is 152 bytes on x86-64, 144 bytes on ARM64 and 160 bytes on RISC-V. The x86-64 bound includes both return slots.
- Reads at most 16 bytes from the caller's wire buffer and calls `quic_vget` at most twice.

### ABI

- Role: L0.
- Symbol: `quic_v2`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `wire`, `available`, `out`. The status is returned in the ABI integer return register.
- Core parsers stage up to 16 available bytes from their frame cursor before calling this function.

### Reference

- [`Quic.V2.reference`](../../lean/Reference/QuicV2.lean) composes two [ETHLIB varint decodes at `c8ebfeda`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean). The reference returns the unconsumed suffix.
- [Execution, runtime premises and linked evidence](../formal/quic-v2.md).

### Proofs

The `equal` statements cover the first return, both nested decoder calls,
the published words, failure rollback, and the public trace. See the
[x86-64](../../lean/Expected/QuicV2X86_64Baseline.lean),
[ARM64](../../lean/Expected/QuicV2ARM64Baseline.lean) and
[RV64GC](../../lean/Expected/QuicV2RISCV64Baseline.lean) statements.

## Function `quic_v3`

Reads three consecutive variable-length integers (RFC 9000 section 16).

### Signature

```
quic_v3(packet, bounds, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `packet` | input | Unvalidated packet bytes |
| `bounds` | input | Two little-endian u64 values, the first byte offset and the independently established exclusive end offset |
| `out` | output | Four little-endian u64 values, the three integers and the next packet-relative offset |

### Returns

- Zero for three complete integers, including longer encodings of small values.
- Status 2 if any integer is absent or truncated. Discard the output on failure. It can contain the completed prefix.

### Caller must

- Provide stable, 8-byte-aligned buffers of the declared extents. The first offset must be at most the end offset. The packet has at least the end offset in accessible bytes. Establish this bound independently of the wire contents.
- Keep the output exclusive and disjoint from both inputs, code and stack through return. The inputs may overlap each other.
- Classify addresses, offsets and each reached two-bit width selector as public. Payload bits can be secret. Control when the helper runs and how later code discloses decoded values.

### Function does

- Starts at the first offset. Checks that a byte remains before reading the selector, then checks the selected width against the remaining extent before reading any tail byte.
- Publishes each complete integer in order. On success the last output word identifies the first unconsumed byte, possibly at the end.

### Function never

- Writes either input, accesses packet bytes outside the indicated interval, retains a pointer, allocates storage or makes an OS call.

### Limits

- Reads at most 24 packet bytes and writes at most 32 output bytes.
- No stack frame. The x86-64 return address uses 8 bytes. At most 320 instructions including the return.

### ABI

- Role: L0. Local symbol `quic_v3` uses the core ABI in section 6.
- Pass pointers in signature order. The integer result register holds the status.

### Reference

- [Three ETHLIB decodes](../../lean/Reference/QuicV3.lean) consume the unparsed suffix after each integer.
- The [Linux vectors](../../tests/runner/v3.c) combine all 64 width triples, eight starting offsets, eight payload patterns and byte counts zero through 25.

### Proofs

The `equal` statements for [ARM64](../../lean/Expected/QuicV3ARM64Targets.lean),
[x86-64](../../lean/Expected/QuicV3X86_64Targets.lean) and
[RV64GC](../../lean/Expected/QuicV3RISCV64Targets.lean) cover three consecutive
ETHLIB decodes through the first return. See the [model and loading assumptions](../formal/quic-v3.md).

## Function `quic_frame_ack`

Handles an ACK frame.

### Signature

```
quic_frame_ack(state, request, packet, scratch, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | portable QUIC state containing a live connection |
| `request` | input | aligned 40-byte ACK parser request |
| `packet` | input | 8-byte-aligned opened packet buffer, independently accessible through the requested end |
| `scratch` | scratch | 16-byte-aligned 12,336-byte scratch with its extent in the first u64 |
| `result` | output | aligned 16-byte ACK parser outcome |

The request contains five u64 fields in order. The fields are the
state-relative connection offset, packet number space (0 Initial, 1
Handshake, 2 Application), frame type (0x02 or 0x03), packet-relative cursor
immediately after the type, and packet-relative packet end. The cursor and
end delimit at most 1,504 accessible bytes of authenticated plaintext.

The result consists of two u64 fields, the packet-relative next cursor and
the transport error. The status is zero for all outcomes under the declared
requirements.

### Caller must

- The state contains a live connection with a negotiated ACK delay exponent
  in 0–20. Sent packet numbers within each space start at zero and have no
  gaps below its next packet number.
- The caller supplies disjoint state, request, packet, scratch, and result
  buffers. The frame offsets lie in the independently accessible input
  extent. The frame cursor may be unaligned within the aligned packet.
- The receive caller passes the packet at receive-workspace offset 224 and
  the separate parser scratch at offset 2,000. Packet opening has finished,
  and no other code can borrow the parser scratch during the call. The
  borrowed range data expires on return from `quic_on_ack`.
- The packet end address is representable without wraparound. The caller
  supplies the live recovery tables and storage required by `quic_on_ack`
  for any accepted range list and grants exclusive access through return.

### Function does

- Decodes the ACK fields per RFC 9000 §19.3. Hands all validated inclusive
  ranges to `quic_on_ack` in descending packet-number order, using the
  current packet number space. Each additional range is separated by at
  least one unacknowledged packet number.
- Consumes the ECN counters in ACK_ECN in the non-ECN transport profile.
- Scales the ACK delay by two to the negotiated exponent in microseconds,
  saturating at the largest unsigned 64-bit value.
- Returns the next cursor and zero on success. Returns a zero cursor and
  FRAME_ENCODING_ERROR for a truncated field. Returns FRAME_ENCODING_ERROR after the
  offending field or field pair for range underflow, or PROTOCOL_VIOLATION
  after the header when its largest packet number is at or above the next
  packet number to send. Recovery is called only on success.

### Function never

- Makes an OS call, borrows the packet plaintext as writable range storage,
  or calls recovery with a partial range list.

### Limits

- Scratch offsets 128 through 12,335 hold up to 763 pairs of two 8-byte
  words. Each additional pair costs at least two plaintext bytes, so every
  possible ACK in a packet can be stored. The parser checks the index before
  each additional write.

### ABI

- Role: L0.
- Symbol: `quic_frame_ack`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `packet`, `scratch`, `result`.
- Result convention: u64 status in the core ABI integer return register.

### Verification

The `equal` [machine proofs, assumptions and linked checks](../formal/quic-frame-ack.md)
cover all seven profiles. Frame bytes, packet number metadata and recovery
control data are public for the trace comparison.

## Function `quic_frame_stream`

Decodes and applies a STREAM body under RFC 9000 section 19.8.

### Signature

```
quic_frame_stream(state, request, packet, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | live QUIC arena |
| `request` | input | four u64 words giving the connection offset, first body byte, exclusive packet end and frame type |
| `packet` | input | packet bytes from the aligned packet base |
| `outcome` | output | two u64 words giving the protocol error and next packet offset |

### Returns

- Status 0 after processing a complete body. The protocol error is zero on acceptance.
- Status 2 for a truncated integer or payload. State and outcome remain unchanged.

### Caller must

- Supply eight-byte-aligned buffers and little-endian words. Use packet-relative offsets with first at most end. Establish a readable packet extent through end independently of encoded lengths.
- Dispatch a STREAM type from 0x08 through 0x0f in an allowed packet space. Supply the live connection and arena invariants of [the STREAM receiver](streams.md#function-quic_on_stream_frame).
- Keep state, outcome and stack separate from each other, the inputs and code.

### Function does

- Reads the stream ID and the offset and length fields selected by the type. An absent offset means zero. An absent length consumes the packet remainder. Integer encodings may be nonminimal.
- Validates the payload length before calling `quic_on_stream_frame` with the aligned payload base, skip, FIN and decoded range. Returns the receiver's protocol error and the offset following the payload.

### Function never

- Retains an argument pointer, writes to the packet or makes an OS call.

### Verification

- [Linked `equal` statements and disclosure for all seven targets](../formal/quic-frame-stream.md)

### Disclosure

- Buffer geometry, request words, field widths, decoded header and rejection are public. On a complete header the caller also establishes the receiver's public directory, credit and receive-queue metadata. Stream payload bytes and subsequent packet bytes are private.
- The caller controls invocation timing and publication of the outcome. It must keep preparation and handling of these results within the same disclosure policy.

### Limits

- The frame occupies 128 bytes on x86-64 including the return address, 112 bytes on ARM64 and 128 bytes on RV64. With nested calls the bounds are 440, 480 and 544 bytes respectively.

### ABI

- Role: L0.
- Symbol: `quic_frame_stream`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `packet`, `outcome`.

## Function `quic_frame_close`

Processes a CONNECTION_CLOSE frame (RFC 9000 sections 19.19 and 10.2.2).

### Signature

```
quic_frame_close(packet, bounds, conn, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `packet` | input | Opened packet bytes through the exclusive end offset |
| `bounds` | input | Three little-endian u64 words holding the first offset, exclusive end offset and decoded frame type |
| `conn` | state | 2,520-byte connection slot |
| `now` | input | Little-endian u64 monotonic clock snapshot in microseconds |

### Caller must

- Supply stable 8-byte-aligned buffers, an ABI stack and a return address.
  Keep the connection exclusive and disjoint from the inputs. Separate the
  stack and executable code from the buffers and from one another. Provide
  ordinary memory with stable mappings and permissions.
- Decode the type first. For transport close (0x1c), start immediately after
  the encoded type. For application close (0x1d), start at the type byte.
  Require the shortest type encoding (one byte). Offsets are relative
  to `packet`. Establish the accessible end independently of the wire data
  and ensure the first offset does not exceed it.
- Treat addresses, offsets, type, integer widths, the reason length, lifecycle
  state, timing inputs and invocation timing as public. The peer error code,
  triggering frame type and reason bytes need not be public.

### Function does

- Uses `quic_v3` to read three integers. In a transport close they are the
  error code, triggering frame type and reason length. In an application
  close they are the frame type, error code and reason length.
- Returns 2 and leaves the connection byte-for-byte unchanged if an integer
  is missing or truncated or the reason extends beyond the supplied end.
- Otherwise sets the reason to `QUIC_ERR_PEER`, passes the error code and
  clock snapshot to `quic_conn_drain` and returns 0. A locally closing
  connection retains its stored error. The caller stops parsing the packet.

### Function never

- Reads the reason text, retains arguments or makes an OS call.

### Verification

- [`equal` statements and disclosure for all seven targets](../formal/quic-frame-close.md)

### Limits

- Stack of its own including any return address on the stack is 80 bytes
  on x86-64, 96 bytes on ARM64 and 160 bytes on RISC-V. Including callees,
  the respective limits are 136, 144 and 208 bytes.

### ABI

- Role: L0.
- Symbol: `quic_frame_close`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `packet`, `bounds`, `conn`, `now`.

## Function `quic_frame_new_cid`

Decodes a NEW_CONNECTION_ID body and updates the connection under
[RFC 9000 section 19.15](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.15).

### Signature

```
quic_frame_new_cid(state, request, packet, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | QUIC arena containing a live 2520-byte connection slot |
| `request` | input | Four little-endian u64 words giving the connection offset, first body byte, exclusive end and frame type |
| `packet` | input | Opened packet through the exclusive end |
| `outcome` | output | Two little-endian u64 words giving the protocol error and next packet offset |

### Returns

- Status 2 reports an invalid or truncated body. The caller reports FRAME_ENCODING_ERROR and discards the output.
- Status 0 returns the position after the 16-byte reset token. The error word is zero on acceptance, 10 for PROTOCOL_VIOLATION or 9 for CONNECTION_ID_LIMIT_ERROR.

### Caller must

- Supply eight-byte-aligned buffers, ordinary stable memory, a valid stack and return address. Separate each writable region from the other buffers, stack and code. The two inputs may overlap.
- Dispatch type 0x18 in an allowed packet space. Establish the readable packet extent independently of the wire data. The packet-relative offsets satisfy first ≤ end.
- Supply an aligned state-relative connection offset. The live slot holds at most two distinct active sequence numbers in the QUIC varint range. Each is at least the recorded retirement floor. NONE denotes an absent spare or an empty retirement queue.
- Treat addresses, request fields, sequence numbers, retirement controls and CID lengths as public. CID and reset token bytes may be private.

### Function does

- Decodes both varints and checks the retirement floor, the ID length of 1 to 20 bytes and the complete reset token before updating state.
- Rejects a NEW_CONNECTION_ID when the peer uses an empty connection ID. Advances the retirement floor monotonically, including on a duplicate sequence. An ID below the recorded floor requires a retirement.
- Keeps the active ID and one spare. Promotes a surviving spare with its token when the active ID retires, then fills the vacant slot if the new sequence is distinct. A new ID record has a zero-padded 24-byte payload.
- Queues a retirement without overwriting a different unsent request. Returns error 9 if the result needs a third live ID or more than one distinct pending retirement. The single pending word is a stricter resource limit than the retirement tracking capacity recommended in [section 5.1.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-5.1.2).
- Preserves the full state on failure or protocol rejection. Also preserves the outcome on status 2.

### Function never

- Calls another function, makes an OS call or retains a pointer.

### Verification

- [Linked `equal` statements and disclosure for all seven targets](../formal/quic-frame-new-cid.md)

### Disclosure

- Public inputs include the buffer locations and extents, request words and reached varint widths. Once both varints decode, the sequence numbers, cursor and any following length byte are public.
- The active ID length, active and spare sequence numbers, retirement floor and pending retirement are public. The status, error and next offset may be disclosed.
- ID bytes, reset tokens, subsequent packet bytes and unrelated state remain private. The caller protects the arena, temporary stack contents and caller-clobbered registers. It controls invocation timing, prepares the inputs and uses the outcome under this [disclosure policy](../../lean/Expected/QuicFrameNewCidPublic.lean).

### Limits

- Stack use is 112 bytes on ARM64 and 128 bytes on RV64 and x86-64, including the x86-64 return address.

### ABI

- Role: L0.
- Symbol: `quic_frame_new_cid`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `packet`, `outcome`.

### Reference

The [reference](../../lean/Reference/QuicFrameNewCid.lean) uses ETHLIB's
frame decoder and validity predicate. The [admission theorem](../../lean/Proofs/QuicFrameNewCidAdmission.lean)
accounts for every sequence after acceptance. The [vectors](../../tests/verification/quic_frame_new_cid_vectors.c)
cover truncation at every byte boundary, duplicate sequences, promotion,
retirement conflicts and guards.

## Function `quic_on_crypto`

Handles CRYPTO data.

### Signature

```
quic_on_crypto(space, offset, data, len) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | input | u64: 0 Initial, 1 Handshake, 2 Application |
| `offset` | input | u64 |
| `data` | input | `len` bytes |
| `len` | input | u64 |

### Function does

- Adds the data to the receive block of the space: at most 4 separate ranges in 4080 bytes.
- Hands the complete messages to TLS (`quic_tls_feed`).
- Returns 0, CRYPTO_BUFFER_EXCEEDED, INTERNAL_ERROR, or the error of `quic_tls_feed`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_crypto`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `space`, `offset`, `data`, `len`.

## Function `quic_crx_touches`

Tells whether a query range overlaps or is exactly adjacent to received CRYPTO data.

### Signature

```
quic_crx_touches(received, query, touches) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `received` | input | 72 bytes at `SP_CRX_NR`, an unsigned u64 count followed by four pairs of u64 block offsets |
| `query` | input | 16 bytes, u64 start followed by u64 end |
| `touches` | output | u64, either 0 or 1 |

All integer fields are little-endian. Only the first `count` received pairs are active.

### Caller must

- Supply the fixed extents above with 8-byte aligned bases, and a count from 0 to 4 inclusive.
- Lend readable inputs and a writable output for the duration of the call. The output is disjoint from the inputs, code and return stack slot. Concurrent work must respect these loans.
- Treat the query endpoints, count and active received endpoints as public reassembly metadata when preparing the call, choosing when to invoke it and using the result. The unused pairs and previous output bytes may contain arbitrary data.

### Function does

- Writes 1 if some active pair satisfies `pair.start ≤ query.end` and `query.start ≤ pair.end` under unsigned comparison. Otherwise it writes 0. Equality at either endpoint counts as a touch.
- Returns status 0 for every permitted call and preserves every byte outside the output.
- Examines at most four pairs. The caller owns all buffers and may reuse them after return.

### Function never

- Calls another function, retains a pointer, allocates, queues an action or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_crx_touches`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `received`, `query`, `touches`.

### Reference

[CRYPTO reassembly requirements](#function-quic_crx_touches) and the packet-number-space layout in `include/state.inc` define this internal query. Its [Lean reference](../../lean/Reference/QuicCrxTouches.lean) applies the inclusive endpoint comparisons to the active received pairs.

### Caller integration

`quic_on_crypto` is the only caller. It initializes the received count to zero when opening the block and passes a capacity of four to `quic_ranges_add`. The TLS consumer only removes or trims ranges. At the call, the received loan begins at `SP_CRX_NR`, and the query and result occupy distinct eight-byte-aligned stack slots of 16 and 8 bytes. The query and result offsets from the caller's current stack pointer are 32 and 48 on x86-64, 96 and 112 on ARM64, and 112 and 128 on RISC-V. The return uses the normal continuation of the call. The caller consumes the result before reusing either slot. The ARM64 capacity test reads the low byte and tests bit 2, which is equivalent to testing for a full range list for counts from 0 to 4.

### Verification

[Baseline proof registration and replay](../formal/quic-crx-touches.md) records seven linked profiles, their caller and platform assumptions, and the Section 3 comparison against the frozen reference.

### Lean equality

The `equal` statements cover all seven targets across
[ARM64](../../lean/Expected/QuicCrxTouchesARM64Equal.lean),
[x86-64](../../lean/Expected/QuicCrxTouchesX86Equal.lean) and
[RV64](../../lean/Expected/QuicCrxTouchesRISCV64Equal.lean).

## Function `quic_conn_output`

Sends the datagrams of a connection.

### Signature

```
quic_conn_output(state, connection_offset, scratch) -> status
```

### Function does

- Builds datagrams while the action room, the amplification limit and sendable
  frames allow. It appends one SEND action per datagram and then charges its
  bytes to `C_TX_BYTES`.
- For a server awaiting address validation, requires unsigned widened
  `3 * C_RX_BYTES >= C_TX_BYTES + MAX_DATAGRAM` before admitting a build.
  On insufficient credit, it calls the loss timer with the current step time.
  The loop checks credit again after a committed SEND, even when the action
  list has run out of room. Recovery keeps any time-threshold loss deadline
  and suppresses PTO while the server is blocked (RFC 9002 Appendix A.8).
- Assesses the congestion window after a successful empty build when
  the connection is active, Application transmit keys are usable, and
  action room, the flight ring, history, and amplification credit permit
  another send. A positive residual window counts as underused when no
  application frame is eligible under flow control and no usable transmit
  space has CRYPTO or a PTO probe pending (RFC 9002 section 7.8).
- Clears the underuse observation when the window is full or when ready
  work is held by the ordinary full-datagram congestion admission gate.
  A committed SEND admitted through that gate also clears the observation
  if it fills the window. External stops, build failures, and empty builds
  with ready work and ordinary congestion admission preserve the prior
  assessment.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 1344 bytes on x86-64 (return address included), 1344 bytes on ARM64, 1360 bytes on RISC-V.
- The credit comparison covers all unsigned 64-bit stored counter values.
  Interpreting the counters as lifetime byte totals requires that accumulated
  receive bytes and the committed transmit-byte addition fit in those fields.

### ABI

- Role: L0.
- Symbol: `quic_conn_output`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: writable step state, borrowed aligned 8-byte connection
  offset, writable step scratch. The offset identifies a live connection in
  the state. Scratch carries the step's action-list context.
- Returns `QUIC_OK` after sending or when the current step cannot send further.

## Function `quic_datagram`

Builds and protects one datagram and records each packet in send order.

### Signature

```
quic_datagram(state, request, scratch, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | well-formed node state, including the connection, flight ring, history descriptor and heap |
| `request` | input | two u64 words, the state-relative offset of the live connection and logical datagram capacity |
| `scratch` | scratch | `QUIC_SCRATCH_SIZE` bytes with the initialized size header |
| `outcome` | output | fixed 1208-byte record with a u64 datagram byte count and a 1200-byte wire buffer |

### Caller must

All argument buffers start at an 8-byte boundary, are pairwise disjoint,
and remain borrowed for the call. The result exposes the byte count and
that many bytes from the wire buffer. The state supplies valid transmit keys
and a nondecreasing `ST_NOW`.

### Function does

- Builds at most one packet from each transmit-enabled, undiscarded space, in Initial, Handshake, Application order.
- Pads to 1200 bytes a datagram with a client Initial packet or a server Initial packet that elicits an ACK.
- Reserves chronological history before attempting a build that could consume a packet number or pending frame. The QPH descriptor owns the reservation across calls, including storage obtained during a call with an empty outcome.
- Counts prepared ack-eliciting packets against the available flight-ring records before building another packet.
- After each packet is protected and its ordinary send effects are committed, appends its packet number, `ST_NOW`, and space with ACKED clear. It sets `QPH_NONELICITING` (bit 3) exactly when the finalized packet lacks `SRF_ELICIT`. A clear provenance bit by itself leaves the classification unknown to the RTT fallback for entries written by older senders. The history includes ACK-only, padded, and CONNECTION_CLOSE packets. The existing flight-ring admission applies to ack-eliciting packets.
- Returns zero with the datagram byte count, which is zero if no packets were prepared. If history cannot grow after a prefix has been prepared, finalizes and returns that prefix. Later packet numbers and pending frames are left available for a subsequent invocation.
- Returns `QUIC_BUFFER_TOO_SMALL` if the logical datagram capacity is below 1200 bytes or the first history reservation fails. In either case the portable state is unchanged.

### Function never

- Issues OS calls, queues an action, or retains the borrowed request, scratch, or outcome.
- Exposes scratch contents or unused wire room. Packet metadata and final length are public send information. Keys and plaintext remain subject to the protection requirements and caller ownership rules.

### Limits

- Datagram bytes produced: up to 1200.
- Stack of its own: 624 bytes on x86-64 (return address included), 624 bytes on ARM64, 640 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_datagram`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `scratch`, `outcome`.

### Sources

- [RFC 9000 §12.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-12.2) defines packet coalescing and [RFC 9000 §14.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-14.1) defines Initial datagram padding.
- [RFC 9002 §7.6.2](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.6.2) and [Appendix B.8](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-B.8) use packets across number spaces in send order, including acknowledgments of packets between the eligible lost endpoints.

- [RFC 9002 §5.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-5.1) and [Appendix A.7](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.7) specify sampling from the largest newly acknowledged packet when any newly acknowledged packet elicits an ACK. The repository defines the history layout and provenance bits in [state.inc](../../include/state.inc).

### Verification

- The linked sender fixtures check real ACK-only packets (including a padded packet) and a real eliciting probe, history exhaustion, and flight-ring exhaustion. They passed on Linux x86-64, Linux ARM64, Linux RISC-V, and native macOS ARM64 against assembly revision `ddf0f2b4b883be8a9e80049c5b6233ad9038ebcc`. Linux ARM64 and RISC-V used QEMU. [Fixtures](../../tests/verification/quic_datagram_vectors.c)
- The reference proof covers history count, entry extent, packed provenance and ACKED initialization, and prepared flight capacity. The fetched `Quic.Datagram.ARM64.classify_steps` proof covers four instructions from prepared public space and readable finalized flags. The fetched `Quic.Datagram.ARM64.publish_steps` proof covers four instructions from prepared metadata and writable history, including publication of the updated count after the entry. The predicates state the modeled instruction counts, memory permissions and stable executable mappings at their cutpoints. Classification preserves memory and performs no call. Publication has the specified writable-memory effects and performs no call. [Reference proof](../../lean/Proofs/QuicDatagramReference.lean) · [Expected ARM64 predicates](../../lean/Expected/QuicDatagramARM64Publication.lean) · [Fetched ARM64 proofs](../../lean/Proofs/QuicDatagramARM64Publication.lean)
- Lean 4.29.1 checked both ARM64 theorems with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`. The independent specification was frozen at `76baec24`, before generation of the seven-profile assembly artifacts for `ddf0f2b4`. The linked-image receipt `datagram-linked-ddf0f2b.json` (SHA-256 `8f97c8032ac4caa54a3d05d479e7ee03ea2a34f7aa7d894f5331bafbcbfec145`) binds the eight instructions at offsets `0x240` through `0x25c` for Linux, macOS, and Windows ARM64. The checker trusts the artifact extraction and loader mapping. [Image checker](../../tests/verification/check_datagram_publication_image.py)
- Whole-function verification remains open under ARCHITECTURE.md §8. The two cutpoints assume prepared addresses and do not establish their validity from caller input or the ABI. Open composition includes `quic_space`, `quic_history_reserve` and its allocator, `quic_packet_build` and frame selection, the padding zeroing leaf, and `quic_packet_finish` and its crypto, flight and key-discard calls. Whole-call status, rollback, caller commit and ownership, ABI and cumulative bounds, concurrency, confidentiality, and caller effects remain open. History storage belongs to the connection and its cleanup belongs to the connection destructor. The x86-64 and RISC-V classification instructions have fixture coverage on Linux.

## Function `quic_packet_finish`

Protects and records a built packet.

### Signature

```
quic_packet_finish(packet, datagram)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `packet` | in/out | 160-byte packet record, with datagram offsets for the packet start and long header Length |
| `datagram` | in/out | Aligned 1,200-byte datagram containing the packet and space for its tag |

### Function does

- Writes the Length of a long header.
- Protects the packet.
- Records an ack-eliciting or padded packet.
- A client discards its Initial keys when it sends its first Handshake packet (RFC 9001 section 4.9.1).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_packet_finish`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.
- Argument order: `packet`, `datagram`.

## Function `quic_packet_build`

Builds the unprotected header and frames of one packet.

### Signature

```
quic_packet_build(state, request, datagram, packet) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | State arena with the connection, number spaces, Retry token and frame data |
| `request` | input | Three little-endian u64 words giving the connection offset from state, space ID and start offset from the datagram base |
| `datagram` | in/out | Aligned 1,200-byte datagram, including earlier coalesced packets |
| `packet` | output | 160-byte packet record |

### Returns

- Returns `QUIC_OK`. A nonzero payload count at byte 16 identifies a built packet.

### Caller must

- Supply stable, 8-byte-aligned, nonwrapping regions. Keep writable regions exclusive and disjoint from each other, the request, code, constants and the callee stack, including physical aliases.
- Supply a live connection with a destination ID of at most 20 bytes, an eight-byte local ID, public client or server role and key phase 0 or 1. Provide readable Retry token storage for a nonempty client token.
- Select space 0 (Initial), 1 (Handshake) or 2 (Application), a next packet number below 2^62 and a start offset at most 1,104. Meet the arena, scheduling and queue requirements of [the frame writer](#function-quic_frames_out).
- Treat offsets, sizes, space ID, role, key phase, packet number, packet record and frame scheduling data as public. Protect identifiers, token bytes, frame payloads and unused datagram room. Only send a packet after filling the Length where applicable and applying packet protection.

### Function does

- Initializes the record with the start offset, header and payload sizes, packet number and space at bytes 0, 8, 16, 24 and 32. The flags, reference count and datagram offset of Length occupy bytes 40, 48 and 56. The last 96 bytes hold up to six recovery references.
- Writes the destination ID in each header. A long header also carries version 1, the local ID and, for Initial, the client's Retry token or an empty token. Reserves two bytes for Length in a long header and records zero for the Length offset in a short header.
- Limits the Initial token to 1,161 bytes minus the start offset and destination ID length. A larger token leaves only the long header through the local ID in provisional room, with zero header and payload counts. No frame work or packet number is consumed.
- Writes the low four packet number bytes in network order. Invokes the frame writer after the header with 16 bytes reserved for the tag. Increments the space's next packet number exactly when the writer reports a nonempty payload.

### Function never

- Changes earlier packets or the reserved tag room, retains argument pointers or makes an OS call.
- Commits an empty packet. Header and provisional frame bytes may remain in unused room.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_packet_build`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `datagram`, `packet`.

### Reference

- [Header construction, frame selection and packet number commitment](../../lean/Reference/QuicPacketBuild.lean).

### Proofs

- The `equal` statements cover the linked packet builder on all seven targets, including the empty-payload and oversized-token paths. [x86-64](../../lean/Expected/QuicPacketBuildX86Machine.lean) · [ARM64](../../lean/Expected/QuicPacketBuildARM64Machine.lean) · [RV64](../../lean/Expected/QuicPacketBuildRISCV64Machine.lean) · [Assumptions and checks](../formal/quic-packet-build.md)

## Function `quic_may_elicit`

Decides whether the packet builder may add an ack-eliciting frame.

### Signature

```
quic_may_elicit(connection, packet_fields, space_flags, needs_ref, allowed) -> status
```

### Arguments and output

Each buffer is aligned to 8 bytes. Each field is a little-endian unsigned 64-bit word.

| Name | Role | Accessible extent and layout |
|---|---|---|
| `connection` | input | At least 2240 bytes of the current connection, covering `C_SENT_CAP` (2200), `C_SENT_COUNT` (2216), `C_IN_FLIGHT` (2224), and `C_CWND` (2232). |
| `packet_fields` | input | 16 bytes starting at packet offset 40, with `PK_FLAGS` at relative offset 0 and `PK_NREFS` at relative offset 8. The existing ack-eliciting flag is `SRF_ELICIT` (mask 2). |
| `space_flags` | input | 8 bytes at `SP_FLAGS` of the packet's space record. The pending probe flag is `SPF_PROBE` (mask 8). |
| `needs_ref` | input | 8 bytes. A nonzero word means the frame requires a recovery reference. |
| `allowed` | output | 8 bytes, written as the canonical word 0 or 1. |

### Caller must

- Supply valid accessible extents, the standard core stack and return address, and stable ordinary memory for the invocation. Use the current packet's connection and space.
- Keep the output exclusively writable and separate from all inputs, the callee stack, and executable memory. The read-only space word may be within the declared connection extent.
- Treat intermediate registers, flags and released callee stack slots as private.

### Function does

- Requires `C_SENT_COUNT < C_SENT_CAP`, including when the packet already elicits acknowledgments or a probe is due.
- Requires `PK_NREFS < SR_MAX_FRAMES` (6) when the frame requires a reference.
- Requires one of the following congestion conditions. The packet is already marked ack-eliciting. A probe is due in this space. The mathematical sum of bytes in flight and `MAX_DATAGRAM` (1200) fits in the congestion window. An already admitted packet receives no second congestion charge from this gate. An unsigned addition overflow cannot satisfy the window test.
- Writes the complete Boolean and returns `QUIC_OK` (0) for every valid call. Ring exhaustion, reference exhaustion and congestion are ordinary admission outcomes. All input word patterns have defined results.
- Discloses the Boolean at the declared output. The instruction path and memory access locations depend on public addresses and the target profile.

### Function never

- Changes its inputs, uses previous output contents, allocates, or makes OS calls.

### Limits

- Stack below entry SP is at most 64 bytes. Including the incoming return slot and the nested call's return slot, x86-64 uses 72 bytes. ARM64 and RV64GC use 64 bytes including their saved link registers.
- The only nested call is [`quic_ring_free`](recovery.md#function-quic_ring_free), with the same connection pointer and a private aligned 8-byte stack result.

### ABI

- Role: L0.
- Symbol: `quic_may_elicit`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Pointer order follows the signature. The standard integer return register holds status.

### Reference

The pinned ETHLIB QUIC source provides packet handling and no recovery congestion admission predicate. RFC 9002 defines in-flight and ack-eliciting packets, the congestion-window constraint, and the probe exception. The 1200-byte reservation, the packet bit used for repeat admission, and the two capacities specify the local packet builder. The Lean reference uses a mathematical addition for the congestion-window condition. [Pinned ETHLIB source](https://github.com/bitminetech/EthLib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic) · [RFC 9002 §2](https://www.rfc-editor.org/rfc/rfc9002.html#section-2) · [RFC 9002 §6.2.4](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.4) · [RFC 9002 §7](https://www.rfc-editor.org/rfc/rfc9002.html#section-7) · [RFC 9002 §7.5](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.5) · [Lean reference](../../lean/Reference/QuicMayElicit.lean)

### Proofs

Proof ID `equal` covers [the seven core profiles](../formal/quic-may-elicit.md#registered-section-8-baseline).
The expected statements instantiate the shared baseline for
[x86-64](../../lean/Expected/QuicMayElicitX86Baseline.lean),
[ARM64](../../lean/Expected/QuicMayElicitARM64Baseline.lean) and
[RV64GC](../../lean/Expected/QuicMayElicitRVBaseline.lean).
The addresses, extents, target and continuation are public. Input words,
prior output contents and private stack bytes are secret. Only the result
Boolean is disclosed. The caller protects scratch state and controls
invocation timing and subsequent use of the result.

## Function `quic_elicit`

Marks a packet that carries an ack-eliciting frame as ack-eliciting and in
flight, using the terms defined in [RFC 9002 §2](https://www.rfc-editor.org/rfc/rfc9002.html#section-2).

### Signature

```
quic_elicit(flags)
```

- State `flags` is the packet's eight-byte `PK_FLAGS` word at offset 40.
  It is an unsigned little-endian bitset, aligned to eight bytes. All initial
  bit patterns are valid.
- Returns `QUIC_OK` (0).

### Caller must

- Pass a readable and writable eight-byte flags word whose accessible extent
  is established by the packet allocation. Keep it live and exclusively
  borrowed during the call, disjoint from code, constants and the return slot.
- Supply the core ABI entry stack and return path. Concurrent calls must
  use separate flags words or serialize access.

### Function does

- Sets `SRF_ELICIT` (bit 1) and `SRF_FLIGHT` (bit 2), preserving every
  other bit and all memory outside the flags word.

### Function never

- Calls another function, makes an OS call, retains the argument, or transfers
  ownership.

### Effects

- The caller retains ownership of the updated flags word. Entry and return
  control, stack and flags addresses, access widths and extents are public.
  The initial flags value and unrelated packet bytes are private. Status and
  the updated flags word are the permitted disclosures. The caller controls
  preparation, invocation timing and use of the returned word.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes
  on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_elicit`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `flags`.

### Reference

- [Lean reference](../../lean/Reference/QuicElicit.lean).

### Proofs

The registered Section 8 `equal` statements cover the core leaf on each target.

| ISA | Target profiles | Expected statement |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [Quic.Elicit.X86_64](../../lean/Expected/QuicElicitX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Quic.Elicit.ARM64](../../lean/Expected/QuicElicitARM64Baseline.lean) |
| RV64GC | Linux | [Quic.Elicit.RISCV64](../../lean/Expected/QuicElicitRVBaseline.lean) |

The [development verification record](../formal/quic-elicit.md) identifies
the theorem providers, linked runners, entry premises and validation status.

## Function `quic_add_ref`

Adds a frame reference to a packet under construction.

### Signature

```
quic_add_ref(packet, ref) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `packet` | state | 160-byte packet construction record, aligned to 8 bytes |
| `ref` | input | 16-byte frame reference, aligned to 8 bytes |

### Caller must

- Supply an exclusively writable packet with its established used count at offset 48 and six 16-byte frame-reference slots starting at offset 64. The count is an unsigned little-endian 64-bit integer smaller than six. The packet and reference extents must fit in ordinary memory without address wrap.
- Keep the packet, reference, code, constants and return stack storage disjoint. Keep the immutable reference readable and the packet exclusively borrowed through return, including against re-entry or concurrent access.
- Prepare bytes 0, 1, 2–3 and 4–7 with the low 8 bits of kind, low 8 bits of flags, low 16 bits of slot generation and low 32 bits of slot or value, respectively. Bytes 8–15 hold the full offset-and-length word. All fields are little-endian.
- In the packet builder, use the successful reference-capacity gate before each append. This gate reads the same count from the packet; the intervening frame encoding does not append another reference. The reference temporary occupies the first 16 bytes of `SC_FRAME` only after its previous contents have had their last use.

### Function does

- Copies the reference into slot `count` and then increments the used count by one.
- Returns `QUIC_OK` (zero). The updated packet is the only result other than status.
- Reads the two reference words and the public count. The packet, reference and return addresses are public. The written record may disclose the supplied reference bytes to the packet owner.

### Function never

- Reads any existing reference slot or modifies bytes outside the selected slot and used count.
- Makes an OS call, calls another function or retains a pointer.

### Limits

- One 16-byte append per call. A full packet is outside the entry contract.
- Own stack, including return address, is 8 bytes on x86-64 and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_add_ref`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `packet`, `ref`, each passed by pointer.

### Lean reference

The [local Lean reference](../../lean/Reference/QuicAddRef.lean) uses the packet layout and record field widths at asm-quic commit `32bb65744bf20f135a0dfeaef89d4cd7278254d6`. ETHLIB QUIC at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` has no corresponding packet-construction record.

### Lean equality

The `equal` statements cover all seven targets across
[ARM64](../../lean/Expected/QuicAddRefARM64.lean),
[x86-64](../../lean/Expected/QuicAddRefX86_64.lean) and
[RV64](../../lean/Expected/QuicAddRefRISCV64.lean).

The seven profiles prove that the linked instruction bytes return zero, append the reference, increment the count, and preserve memory outside the count and selected slot. The statements also cover the return state and establish that the access trace depends only on public inputs. The [ARM64 proofs](../../lean/Proofs/QuicAddRefARM64Equal.lean) and [x86-64 proofs](../../lean/Proofs/QuicAddRefX86_64Equal.lean) cover Linux, Windows and macOS. The [RISC-V proof](../../lean/Proofs/QuicAddRefRISCV64Equal.lean) covers Linux with stable ordinary RAM and exclusive contiguous backing for the packet window.

## Function `quic_frames_out`

Writes the frames of one packet after its header.

### Signature

```
quic_frames_out(state, request, packet, datagram, advance) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | State arena containing the connection, packet number spaces, CRYPTO bytes and stream queues |
| `request` | input | Three little-endian u64 words giving the connection and space record offsets from state, then the start offset from the datagram base |
| `packet` | in/out | 160-byte packet construction record |
| `datagram` | in/out | Aligned 1,184-byte prefix of a 1,200-byte datagram |
| `advance` | output | Little-endian u64 committed frame byte count |

### Returns

- Returns `QUIC_OK` and writes the committed byte count, including zero when no frame is emitted.

### Caller must

- Supply stable, nonwrapping, 8-byte-aligned regions of the declared extents. Keep writable arguments exclusive and disjoint from each other, the request, code, constants and the callee stack, including physical aliases.
- Supply a live connection. The packet space ID at byte 32 is 0, 1 or 2 and selects the supplied space record in that connection. Start is at most 1,184. The entire 1,200-byte datagram must fit without address wrap. Reserve its final 16 bytes for authentication.
- Supply valid send and recovery records with at most six references. The close error fits in 62 bits. The CRYPTO cursor is at most the length of the accessible send buffer and its length is below 2^48.
- Meet the range and timestamp requirements of `quic_ack_frame` for nonempty ranges, and the layout, queue, list and credit requirements of `quic_app_pending` and `quic_app_frames` for the application connection.
- Treat request, layout, all packet record bytes, timing, lengths and scheduling metadata as public. Protect CRYPTO and stream bytes, challenge data and the datagram. Consume only the reported bytes starting at the requested offset. Uncommitted room may contain provisional stream writes.

### Function does

- In closing state, emits at most one CONNECTION_CLOSE if pending with at least 24 bytes of room. Uses the application close in Application space and a transport close with APPLICATION_ERROR in earlier spaces for an application error. Clears the pending bit after the last eligible space.
- Otherwise considers an immediate, due or piggybacked ACK first. Resets the ACK count, deadline and immediate flag only after writing an ACK.
- Appends admitted CRYPTO bytes and records their range. In active Application space, passes the remaining room and recovery state to `quic_app_frames`.
- Tries PING for a probe or application keep-alive only when the packet has no ack-eliciting frame. Clears the probe flag when the packet is ack-eliciting.

### Function never

- Changes bytes before the requested start, retains borrowed pointers, allocates memory or makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_frames_out`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `packet`, `datagram`, `advance`.
- Returns the unsigned 64-bit status in RAX, x0 or a0.

### Reference

- [Frame selection, encoding and accounting](../../lean/Reference/QuicFramesOut.lean).

### Proofs

- The `equal` statements cover all seven linked profiles. [ARM64](../../lean/Expected/QuicFramesOutARM64Machine.lean) · [x86-64](../../lean/Expected/QuicFramesOutX86Machine.lean) · [RV64](../../lean/Expected/QuicFramesOutRISCV64Machine.lean) · [Development evidence](../formal/quic-frames-out.md)

## Function `quic_ack_frame`

Writes an ACK frame using the descending ranges of one packet number space.

### Signature

```
quic_ack_frame(space, request, packet, next) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | input | 496-byte packet number space record from `include/state.inc` |
| `request` | input | Three u64 words giving the start offset, current time in microseconds and space ID |
| `packet` | state | Fixed 1184-byte prefix of the datagram, excluding the final 16 bytes reserved for authentication |
| `next` | output | One u64 giving the offset after the frame, or zero if the frame was deferred |

### Caller must

- Supply 8-byte-aligned buffers with the stated accessible extents. Keep both writable buffers exclusive and disjoint from all other arguments, code and the stack.
- Supply start in 0 through 1184 and space ID 0, 1 or 2 for Initial, Handshake or Application.
- Supply one through twelve inclusive ranges with endpoints below 2^62. Each range has smallest at most largest. Ranges descend with at least one missing packet between consecutive ranges.

### Function does

- Return `QUIC_OK`. If fewer than 40 bytes remain, set `next` to zero and preserve the packet.
- Otherwise take the first range and up to one additional range per complete 16 bytes beyond the first 32 bytes of room. Emit type 2 and the ACK fields of [RFC 9000 section 19.3](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.3) using shortest encodings.
- Encode zero delay outside Application. For Application, subtract the largest packet's receive time from the current time, floor at zero, divide by eight rounding down and cap at 1073741823.
- Set `next` to the first offset after the encoded frame. Preserve every packet byte outside the frame.

### Function never

- Makes an OS call or retains an argument.

### Limits

- The largest frame uses at most 198 bytes. A fixed packet buffer can always report deferral at its end.
- The stack frame occupies 96 bytes on x86-64 including the return slot, 144 on ARM64 and 160 on RISC-V. Reserve a further 8 bytes for the nested x86-64 return slot.
- The writer uses at most 26 calls to [quic_vput](#function-quic_vput). Each call has capacity eight for an integer below 2^62.

### ABI

- Role: L0.
- Symbol: `quic_ack_frame`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `space`, `request`, `packet`, `next`.

### Disclosure

- The buffer and code addresses, request words, receive timestamp, range count and initialized range endpoints are public. The caller must be allowed to reveal the emitted ACK and the resulting offset.
- The writer keeps prior packet contents and unused record bytes out of branch decisions and memory addresses. The caller controls preparation, timing and subsequent packet protection.

### Reference

The [ACK reference](../../lean/Reference/QuicAckFrame.lean) passes the selected
intervals to ETHLIB's frame encoder. The [codec proof](../../lean/Proofs/QuicAckFrameCodec.lean)
relates each field to that encoding. The [vectors](../../tests/verification/quic_ack_frame_vectors.c)
check the offset and the entire packet, including the deferral case.

### Proofs

The [`equal` contract](../../lean/Expected/QuicAckFrameMachine.lean)
covers [ARM64](../../lean/Expected/QuicAckFrameARM64Machine.lean),
[x86-64](../../lean/Expected/QuicAckFrameX86Machine.lean) and
[RV64GC](../../lean/Expected/QuicAckFrameRISCV64Machine.lean).
See the [execution and disclosure obligations](../formal/quic-ack-frame.md).

## Function `quic_app_pending`

Queries Application frame eligibility for the delayed ACK heuristic or for
congestion window underuse under RFC 9002 §7.8.

### Signature

```
quic_app_pending(state, connection_offset, mode, pending) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Well-formed QUIC state with a valid, finite linked list of owned streams for the connection. |
| `connection_offset` | input | Aligned little-endian u64 offset of a live connection from the start of `state`. |
| `mode` | input | Aligned little-endian u64 selector. Zero uses the delayed ACK heuristic. A nonzero value checks sendability. |
| `pending` | output | Disjoint, exclusively writable, aligned little-endian u64 Boolean. |

### Caller must

- Synchronize access to the state and supply an in-bounds, acyclic list of
  streams owned by the live connection, with valid slot indices.
- Supply the aligned inputs and exclusive, disjoint output described above.

### Function does

- In delayed ACK mode, reports queued connection frames or pending work on a
  stream with an assigned ID using the existing optimistic piggyback test.
- In sendability mode, checks active state and installed, undiscarded
  Application TX keys. Reports ready connection and stream controls, lost
  stream bytes, new stream bytes within both flow-control limits, and eligible
  FINs. The caller must independently establish active state and usable
  Application TX keys before using zero as evidence of application or
  flow-control underuse. The sender accounts for CRYPTO, PTO and the separate
  packet admission checks.
- Writes 0 or 1 and returns `QUIC_OK`. All inputs are read-only.

### Function never

- Modifies the state or selectors, retains pointers or makes OS calls.

### Limits

- Leaf call. The x86-64 stack footprint is the 8-byte return slot. ARM64 and
  RISC-V use zero stack bytes.

### ABI

- Role: L0. Symbol `quic_app_pending`, local to its object.
- Core ABI for each ISA under ARCHITECTURE.md section 6. The four pointers are
  passed in signature order. The status uses the integer return register.

### Reference

- [Frame eligibility, caller obligations, and layout requirements](../models/quic-app-pending.md).
- [Lean reference](../../lean/Reference/QuicAppPending.lean).

### Lean equality

The `equal` statements cover all seven targets across
[ARM64](../../lean/Expected/QuicAppPendingARM64Baseline.lean),
[x86-64](../../lean/Expected/QuicAppPendingX86_64Baseline.lean) and
[RV64](../../lean/Expected/QuicAppPendingRISCV64Baseline.lean).

## Function `quic_app_frames`

Writes pending application controls and visits the connection’s streams in list order.

### Signature

```
quic_app_frames(state, request, packet, output, advance) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | State arena containing the connection, stream table and send queues |
| `request` | input | Four little-endian u64 words |
| `packet` | in/out | 160-byte packet record |
| `output` | output | Byte buffer of extent `skip + room` |
| `advance` | output | Little-endian u64 count of committed wire bytes |

The request holds the connection byte offset from the state base, packet
space flags, available room and leading skip, in that order.

### Returns

- Returns `QUIC_OK` and stores the total committed length, including zero when nothing fits.

### Caller must

- Use stable, nonwrapping extents with 8-byte-aligned bases. Keep writable arguments exclusive and disjoint from each other, all inputs, code, constants and stack storage, including physical aliases.
- Supply a live connection in a correctly sized arena. Its stream chain must be finite, end in `NONE` and contain distinct valid indices. Each assigned stream must meet the queue, range, ownership and flow-control conditions of `quic_stream_out`.
- Set `skip` below eight and `room` at most 1,200. Supply a valid admission state and at most six packet references. The receive limit, peer stream limit and any pending retirement sequence must fit in 62 bits.
- Treat layout, request words, all 160 packet record bytes, stream and control metadata, status and lengths as public. Keep challenge bytes, stream payloads and the entire output buffer private and protect the packet before transmission.
- Consume only the reported bytes starting at `output + skip`. Stream writes may leave provisional bytes beyond this interval within the supplied room.

### Function does

- Tries HANDSHAKE_DONE, PATH_RESPONSE, RETIRE_CONNECTION_ID, MAX_DATA and MAX_STREAMS in that order. Requires one byte of room for HANDSHAKE_DONE and nine for each other control. Leaves deferred controls pending.
- Marks the packet ack-eliciting for each committed control. PATH_RESPONSE echoes all eight challenge bytes without consuming a recovery slot. Each other control records one reference. RETIRE_CONNECTION_ID preserves the complete sequence number in the second word.
- Skips unassigned streams. Passes the remaining room and current connection credit to each assigned stream. Advances by the committed length returned by `quic_stream_out`.

### Function never

- Reads the previous output, retains borrowed pointers, allocates memory or makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_app_frames`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `packet`, `output`, `advance`.
- Returns the unsigned 64-bit status in RAX, x0 or a0.

### Reference

- [Application frame selection and accounting](../../lean/Reference/QuicAppFrames.lean).

### Proofs

- The `equal` statements cover all seven linked profiles. [ARM64](../../lean/Expected/QuicAppFramesARM64Machine.lean) · [x86-64](../../lean/Expected/QuicAppFramesX86Machine.lean) · [RV64](../../lean/Expected/QuicAppFramesRISCV64Machine.lean) · [Development evidence](../formal/quic-app-frames.md)

## Function `quic_stream_out`

Writes control frames, retransmissions and new data for one stream.

### Signature

```
quic_stream_out(state, request, packet, output, advance) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | in/out | State arena containing the stream, connection and queue |
| `request` | input | Five little-endian u64 words |
| `packet` | in/out | 160-byte packet record |
| `output` | output | Byte buffer of extent `skip + room` |
| `advance` | output | Little-endian u64 count of committed wire bytes |

The request holds the stream and connection byte offsets from the state base,
the packet space flags, available room and leading skip, in that order.
The cursor starts at `output + skip`.

### Returns

- `QUIC_OK` reports the committed length, including zero when nothing was written. A rejected or deferred STREAM attempt stops the pass and preserves earlier progress.

### Caller must

- Supply stable, nonwrapping extents with 8-byte-aligned bases. Hold the writable arguments exclusively and disjoint from all other arguments, code, constants and the return stack, including physical aliases.
- Provide the actual arena size and a valid stream table, assigned stream slot and owning connection. Use a skip below eight and at most 1,200 bytes of room.
- Provide stream ID, application error code, receive limit and send offsets below 2^62. The first-send position must be at most the number of bytes written. Supply at most four nonempty ordered lost ranges within the retained, previously sent interval.
- Satisfy the queue ownership and disclosure conditions of `quic_stream_read` and the packet and admission conditions of `quic_stream_frame`. Keep the packet reference count at most six.
- Treat the request, addresses, control fields, 160-byte packet record, range and queue metadata, status and lengths as public. Keep stream payloads private and protect the completed packet before transmission.
- Consume only the reported bytes from the cursor. A rejected queue may leave provisional payload bytes in the unused part of the output.

### Function does

- Tries RESET_STREAM, STOP_SENDING and MAX_STREAM_DATA in order. Reserves 25 bytes for RESET_STREAM and 17 for either other control. Clears a pending receive credit without sending it once reception is done.
- Stops before data on a reset stream. Otherwise retransmits lost ranges in order, retries a lost FIN when all bytes have gone out, then sends new bytes within both flow-control limits.
- Charges only first transmissions to the stream and connection. Sets FIN on a requested final write only when all remaining bytes fit.
- Uses the reported wire length for the cursor and the separate payload count for range and flow-control accounting. Each committed frame adds one recovery reference and marks the packet ack-eliciting.

### Function never

- Reads pre-call output bytes, retains borrowed pointers, allocates storage or calls the OS.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 192 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_stream_out`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `request`, `packet`, `output`, `advance`.
- Returns the unsigned 64-bit status in RAX, x0 or a0.

### Reference

- [Stream output and recovery accounting](../../lean/Reference/QuicStreamOut.lean).

### Proofs

- The `equal` statements cover all seven linked profiles. [ARM64](../../lean/Expected/QuicStreamOutARM64Machine.lean) · [x86-64](../../lean/Expected/QuicStreamOutX86Machine.lean) · [RV64](../../lean/Expected/QuicStreamOutRISCV64Machine.lean) · [Development evidence](../formal/quic-stream-out.md)

## Function `quic_stream_ref`

Adds a stream control frame reference to a packet under construction.

### Signature

```
quic_stream_ref(kind, generation, slot, packet) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `kind` | input | 8-byte little-endian unsigned integer |
| `generation` | input | 4-byte little-endian stream generation at `S_GEN` |
| `slot` | input | 8-byte little-endian unsigned stream-slot index |
| `packet` | state | 160-byte packet construction record |

### Caller must

- Supply valid argument extents at 8-byte-aligned addresses. Hold the packet exclusively through return, disjoint from the inputs, code, constants and return stack storage.
- Establish a reference count from zero through five in the packet word at offset 48. In `quic_stream_out`, a successful reference-capacity gate certifies this count before the frame is encoded. Frame encoding through this call does not append another reference.
- Supply the stream generation and slot for the frame being encoded. The production kinds are RESET_STREAM (7), STOP_SENDING (8) and MAX_STREAM_DATA (4). All input bit patterns are supported by the packing operation.

### Function does

- Writes the reference into slot `count`, at byte offset `64 + 16 × count`. Within the reference, byte 0 receives the low eight bits of the kind. Byte 1 is zero, bytes 2–3 receive the low 16 bits of the generation, bytes 4–7 receive the low 32 bits of the slot index, and bytes 8–15 are zero.
- Increments the reference count and returns `QUIC_OK` (zero). All other packet bytes and memory are preserved.
- Uses only public argument addresses and the public count for control flow and memory access. The appended reference discloses the packed fields to the packet owner.

### Function never

- Changes the inputs or writes outside the count and the selected packet
  reference slot. It makes no calls and retains no argument pointers.

### Limits

- Appends one reference. A full packet is outside the trusted packet-construction entry contract.
- A leaf on all profiles. Its stack extent is the 8-byte return slot on x86-64 and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0. Symbol `quic_stream_ref`, local to its object.
- Uses the core ABI for each ISA (ARCHITECTURE.md section 6). All four arguments pass by pointer.

### Lean reference

The [Lean reference](../../lean/Reference/QuicStreamRef.lean) uses the stream generation and packet reference layouts at asm-quic commit `32bb65744bf20f135a0dfeaef89d4cd7278254d6`. ETHLIB QUIC at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` provides QUIC frame semantics. This packet-construction record is internal to asm-quic.

### Lean equality

The `equal` statements cover all seven targets across
[ARM64](../../lean/Expected/QuicStreamRefARM64.lean),
[x86-64](../../lean/Expected/QuicStreamRefX86_64.lean) and
[RV64](../../lean/Expected/QuicStreamRefRISCV64.lean).

The [linked development proof](../formal/quic-stream-ref.md) covers
Linux, macOS and Windows on x86-64 and ARM64, plus Linux on RV64GC.
The [RV64GC statements](../../lean/Expected/QuicStreamRefRISCV64.lean)
cover fetched equality and physical count mutation.

## Function `quic_stream_frame`

Writes one STREAM frame.

### Signature

```
quic_stream_frame(state, stream, request, packet, output, report) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | State arena with its byte extent at `ST_SIZE` |
| `stream` | input | 352-byte stream record, which may be part of the arena |
| `request` | input | Eight little-endian u64 words in the order below |
| `packet` | state | 160-byte packet record under construction |
| `output` | output | Aligned byte buffer of extent `skip + room` |
| `report` | output | Two little-endian u64 words giving the payload count and total wire length |

The request gives the stream offset, FIN bit, requested byte count, stream slot, connection byte offset from the state base, packet space flags, available room and leading skip. The skip is the distance from the aligned output base to the caller's packet cursor.

### Returns

- `QUIC_OK` reports both lengths. Two zeros indicate deferral. A FIN alone reports zero payload bytes and a positive wire length.
- `QUIC_BUFFER_TOO_SMALL` means that the header cannot fit, or that a positive request has no room for a payload byte.
- `QUIC_INVALID_ARGUMENT` means that an admitted offset cannot fit the recovery record, or that the queue reader rejected the requested range or its metadata.

### Caller must

- Supply stable inputs and accessible, nonwrapping extents with 8-byte-aligned bases. Each writable argument must be exclusive and disjoint from every other argument, the stack, code and constants, including physical aliases.
- Supply the actual arena size, an aligned connection offset with its admission fields inside the arena, a stream ID below 2^62, a 32-bit slot, a FIN bit of zero or one, a skip below eight and at most 1,200 bytes of room.
- Satisfy the send queue ownership and disclosure conditions of `quic_stream_read`. Keep the sent-record and packet metadata consistent with the stream and connection.
- Treat the request, addresses, record and queue metadata, status and lengths as public. Keep payload bytes private and protect the completed packet before transmission.
- Consume only the reported wire bytes beginning at the cursor. Discard failed outputs, which can contain a provisional payload prefix.

### Function does

- Checks admission with one reference required. Defers on denial. After checking offset representability, also defers an empty request without FIN.
- Encodes the stream ID and offset as shortest varints. Reserves a two-byte length and copies as many requested bytes as fit. Sets FIN exactly when requested and all bytes fit. A header alone suffices for an empty FIN.
- On a write, appends one STREAM recovery reference with the low 16 generation bits, slot, FIN, 48-bit offset and payload count. Marks the packet ack-eliciting.
- Preserves the packet on failure and deferral. Preserves bytes before the cursor and beyond the available room on every path.

### Function never

- Reads pre-call output bytes, retains borrowed pointers, allocates storage or calls the OS.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 224 bytes on ARM64, 240 bytes on RISC-V.
- A packet holds at most six references. A starting offset of 2^48 or more cannot be packed into the recovery record.
- The header occupies 5 through 19 bytes. An admitted nonempty request needs one additional byte to make progress. With 20 bytes of room no capacity error is possible. At most 1,195 payload bytes fit in one frame.

### ABI

- Role: L0.
- Symbol: `quic_stream_frame`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `stream`, `request`, `packet`, `output`, `report`.
- Returns the unsigned 64-bit status in RAX, x0 or a0.

### Proofs

- The `equal` statements cover all seven linked profiles. [ARM64](../../lean/Expected/QuicStreamFrameARM64Machine.lean) · [x86-64](../../lean/Expected/QuicStreamFrameX86Machine.lean) · [RV64](../../lean/Expected/QuicStreamFrameRISCV64Machine.lean) · [Development evidence](../formal/quic-stream-frame.md)

## Function `quic_stream_read`

Copies a range from the retained send queue into a packet buffer.

### Signature

```
quic_stream_read(stream, arena, request, extents, dst) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `stream` | input | 352-byte stream record from `include/state.inc` |
| `arena` | input | State arena containing the chunks at state-relative byte offsets |
| `request` | input | Aligned 16-byte record: stream offset, byte count |
| `extents` | input | Aligned 24-byte record: arena extent, destination extent, destination start |
| `dst` | output | Byte buffer with the accessible destination extent |

The request and extent fields are little-endian unsigned 64-bit words. Destination start is a byte offset from `dst`.

### Returns

- `QUIC_OK` restores the logical order across all requested bytes, or completes a zero-byte read.
- `QUIC_BUFFER_TOO_SMALL` means the destination start or requested range exceeds the independent destination extent.
- `QUIC_INVALID_ARGUMENT` means the nonempty request or send-queue metadata fails validation.

### Caller must

- Supply the fixed-size buffers, the independently accessible arena and destination byte extents, and 8-byte-aligned buffer bases.
- Keep the entire destination exclusive and disjoint from inputs, code, constants and the callee's stack. The stream record may be part of the read-only arena.
- Keep the inputs stable during the call.
- Supply a send arena whose eligible chunk bytes belong to this stream or may be read under the sender's disclosure policy. Arena bounds establish memory accessibility. Heap allocation provenance is a transport-state obligation.
- Treat the request, extents, queue metadata, addresses and resulting status as public. Treat payload bytes as secret and publish copied bytes only under the sender's packet protection policy.
- Discard the provisional destination on failure.

### Function does

- Checks destination capacity first, including for zero-byte requests.
- Accepts a zero-byte request without inspecting the stream or arena.
- For a nonempty request, checks that the range fits in the retained interval `[S_Q_BASE, S_WRITTEN)` and that its end is within the RFC 9000 stream offset bound.
- Follows the queue from `S_Q_HEAD`, checking each aligned, nonzero chunk offset and its positive length before reading any payload. The zero link must coincide with exhaustion of the retained interval.
- Copies only the requested bytes from the validated chunks. On success it writes exactly the requested destination subrange. A malformed later chunk can leave a provisional prefix in the destination.
- Preserves inputs and the bytes outside the requested destination subrange on every return.
- Uses public metadata for all decisions and access addresses.

### Function never

- Reads a pre-call destination byte.
- Retains ownership or makes an OS call.

### Limits

- Traversal has at most as many successful chunk checks as there are bytes in the independently accessible arena plus one terminal or failing check.
- Each requested byte causes at most one payload load and one destination store.
- Owned stack use is the 8-byte return slot on x86-64 and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol `quic_stream_read`, local to its object.
- Convention is the section 6 core ABI.
- Argument order is `stream`, `arena`, `request`, `extents`, `dst`.

### Reference

- [Queue slice and validation](../../lean/Reference/QuicStreamRead.lean).
- [RFC 9000 §19.8](https://www.rfc-editor.org/rfc/rfc9000#section-19.8).
- [ETHLIB STREAM frame validity at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Frame.lean).

### Proofs

- The expected `equal` statements cover the seven linked profiles. [ARM64](../../lean/Expected/QuicStreamReadARM64.lean) · [x86-64](../../lean/Expected/QuicStreamReadX86_64.lean) · [RV64](../../lean/Expected/QuicStreamReadRISCV64.lean) · [Development evidence](../formal/quic-stream-read.md)

## Test vectors

- Scenarios
  - File: [tests/runner/runner.c](../../tests/runner/runner.c): every scenario; garbage sends malformed datagrams.
- transport-interop of libp2p/test-plans
  - File: [tests/interop/](../../tests/interop/).

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_initial_install`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_cid_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_datagram`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_accept`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_send_vn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_vn`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_retry`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_packet_in`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_try_open`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_frames`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_vput`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_v2`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_v3`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_frame_ack`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_frame_stream`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_frame_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_frame_new_cid`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_crypto`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_crx_touches`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_conn_output`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_datagram`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_packet_finish`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_packet_build`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_may_elicit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_elicit`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_add_ref`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_frames_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_ack_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_app_pending`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_app_frames`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_ref`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_stream_frame`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_stream_read`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |
