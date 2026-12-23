# Packet protection

Initial keys, packet and header protection.

## Contents

### Functions

- [`quic_initial_keys`](#function-quic_initial_keys): derives the Initial keys of a connection ID.
- [`quic_packet_seal`](#function-quic_packet_seal): protects a packet.
- [`quic_packet_open`](#function-quic_packet_open): removes the protection of a packet.
- [`quic_retry_tag`](#function-quic_retry_tag): computes the integrity tag of a Retry packet.
- [`quic_expand_label`](#function-quic_expand_label): derives bytes with HKDF-Expand-Label.
- [`quic_derive_keys`](#function-quic_derive_keys): derives packet keys from a traffic secret.
- [`quic_initial_derive`](#function-quic_initial_derive): derives the Initial keys of a checked connection ID.
- [`quic_nonce`](#function-quic_nonce): builds the AEAD nonce of a packet.
- [`quic_hp_mask`](#function-quic_hp_mask): computes a header protection mask.
- [`quic_pn_decode`](#function-quic_pn_decode): decodes a packet number.
- [`quic_mask_header`](#function-quic_mask_header): applies a header protection mask.
- [`quic_seal`](#function-quic_seal): protects a packet in place.
- [`quic_unprotect`](#function-quic_unprotect): removes the header protection of a packet in place.
- [`quic_open`](#function-quic_open): decrypts a packet in place, its header protection off.

### Types

- [`ConnectionId`](#type-connectionid): a QUIC connection ID of 0 to 20 bytes.
- [`PacketKeys`](#type-packetkeys): the keys of one direction of a packet number space.
- [`InitialKeys`](#type-initialkeys): the Initial keys of both directions.
- [`PlainPacket`](#type-plainpacket): a packet to protect: its number, its header and its frames.
- [`OpenRequest`](#type-openrequest): a protected packet to open.
- [`OpenedPacket`](#type-openedpacket): an opened packet: its number, its header and its frames.
- [`PacketScratch`](#type-packetscratch): the work area of `quic_packet_seal` and `quic_packet_open`.

### Constants

- `QUIC_PACKET_SCRATCH`: bytes of a PacketScratch: 5208.
- `QUIC_MAX_PACKET`: the largest Retry packet `quic_retry_tag` takes: 1500 bytes.

## Spec

- Document: [RFC 9001](https://www.rfc-editor.org/rfc/rfc9001), QUIC-TLS.
- Section: 5 (packet protection), with the varint and packet number rules of RFC 9000 section 16 and appendix A.3.

## Function `quic_initial_keys`

Derives the client and server Initial keys of a Destination Connection ID (RFC 9001 section 5.2).

### Signature

```
quic_initial_keys(dcid, keys) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dcid` | input | [`ConnectionId`](#type-connectionid) |
| `keys` | output | [`InitialKeys`](#type-initialkeys) |

### Returns

- `QUIC_OK`: `keys` holds the client keys, then the server keys.
- `QUIC_INVALID_ARGUMENT`: The length of `dcid` is above 20.

### Caller must

- Supply a readable 32-byte connection ID and a separate writable 96-byte destination, both aligned to eight bytes.
- Meet the [platform and stack conditions](../formal/quic-initial-keys.md). Keep the input stable and the output exclusive through return.
- Treat addresses, length and status as public. Protect the payload, keys and stack residue.

### Function does

- Rejects lengths above 20 before reading the payload. On rejection, preserves the destination.
- Takes initial_secret = HKDF-Extract(initial_salt of QUIC version 1, the ID bytes).
- Takes the client and server secrets with HKDF-Expand-Label "client in" and "server in", 32 bytes each.
- Derives the key, IV and header protection key of each secret (`quic_derive_keys`).

### Function never

- Writes outside `keys` and its own stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- Stack: 2032 bytes on x86-64 (return address included), 2000 bytes on ARM64, 2160 bytes on RISC-V, callees included.

### Reference

- The [Lean reference](../../lean/Reference/QuicInitialKeys.lean) specifies both statuses and all 96 success bytes.

### Proofs

- The [`equal` proof](../formal/quic-initial-keys.md) covers both paths, the core ABI and paired traces. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicInitialKeysX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicInitialKeysARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicInitialKeysRISCV64Registered.lean).

### ABI

- Role: L2.
- Symbol: `quic_initial_keys` (`_quic_initial_keys` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `dcid`, `keys`.

## Function `quic_packet_seal`

Protects a packet: AEAD over the frames, then header protection (RFC 9001 sections 5.3 and 5.4).

### Signature

```
quic_packet_seal(keys, packet, scratch, sealed) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | [`PacketKeys`](#type-packetkeys) |
| `packet` | input | [`PlainPacket`](#type-plainpacket) |
| `scratch` | scratch | [`PacketScratch`](#type-packetscratch) |
| `sealed` | output | [`ByteList`](node.md#type-bytelist): the protected packet |

### Returns

- `QUIC_OK`: `sealed` holds the header, the sealed frames and the 16-byte tag.
- `QUIC_BUFFER_TOO_SMALL`: The scratch is below `QUIC_PACKET_SCRATCH` bytes, or `sealed` has no room for header + payload + 16 bytes.
- `QUIC_INVALID_ARGUMENT`: A ByteList of `packet` lies outside it; the header is empty, above 256 bytes, or shorter than its packet number; the payload is above 1504 bytes; or packet number and payload together are below 4 bytes.

### Function does

- Takes the packet number length from the two low bits of the first header byte.
- Seals the payload with AES-128-GCM: the nonce is the IV XOR the packet number, the header is the associated data.
- Masks the low 4 bits (long header) or 5 bits (short header) of the first byte and the packet number bytes with AES-ECB of the 16-byte sample at 4 bytes after the packet number start.

### Function never

- Writes outside the scratch, `sealed` and its own stack.
- Makes an OS call.

### Limits

- Stack: 1848 bytes on x86-64 (return address included), 1840 bytes on ARM64, 1952 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `quic_packet_seal` (`_quic_packet_seal` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `packet`, `scratch`, `sealed`.

## Function `quic_packet_open`

Removes the header protection of a packet, decodes its packet number and decrypts its frames (RFC 9001 sections 5.3 and 5.4).

### Signature

```
quic_packet_open(keys, request, scratch, opened) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | [`PacketKeys`](#type-packetkeys) |
| `request` | input | [`OpenRequest`](#type-openrequest) |
| `scratch` | scratch | [`PacketScratch`](#type-packetscratch) |
| `opened` | output | [`OpenedPacket`](#type-openedpacket) |

### Returns

- `QUIC_OK`: `opened` holds the packet number, the header without protection and the frames.
- `QUIC_BUFFER_TOO_SMALL`: The scratch is below `QUIC_PACKET_SCRATCH` bytes, or `opened` has no room for the packet.
- `QUIC_INVALID_ARGUMENT`: The packet ByteList lies outside `request`.
- `QUIC_INVALID_PACKET`: The packet is above 1776 bytes, its packet number offset is not inside it, it is too short for the sample or the tag, or its header is above 256 bytes.
- `QUIC_DECRYPT_FAILED`: The tag does not match.

### Function does

- Takes the sample at 4 bytes after the packet number offset and removes the header protection.
- Decodes the full packet number from the truncated one and the largest received (RFC 9000 appendix A.3).
- Opens the payload with AES-128-GCM; the frames start at the first multiple of 8 after the header in `opened`.

### Function never

- Writes outside the scratch, `opened` and its own stack.
- Makes an OS call.

### Limits

- Stack: 1848 bytes on x86-64 (return address included), 1840 bytes on ARM64, 1952 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `quic_packet_open` (`_quic_packet_open` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `request`, `scratch`, `opened`.

## Function `quic_retry_tag`

Computes the Retry Integrity Tag of a Retry packet (RFC 9001 section 5.8).

### Signature

```
quic_retry_tag(odcid, retry, scratch, tag) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `odcid` | input | [`ConnectionId`](#type-connectionid): the Original Destination Connection ID |
| `retry` | input | [`ByteList`](node.md#type-bytelist): the Retry packet without its tag |
| `scratch` | scratch | u64 size, then room for a ByteList of the pseudo-packet |
| `tag` | output | 16 bytes |

### Returns

- `QUIC_OK`: `tag` holds the tag.
- `QUIC_INVALID_ARGUMENT`: The length of `odcid` is above 20, or the packet is above 1500 bytes.
- `QUIC_BUFFER_TOO_SMALL`: The scratch has no room for the pseudo-packet.

### Function does

- Builds the Retry pseudo-packet: the ODCID length byte, the ODCID, then the packet.
- Seals an empty plaintext with AES-128-GCM under the fixed key and nonce of QUIC version 1, the pseudo-packet as the associated data.

### Function never

- Writes outside the scratch, `tag` and its own stack.
- Makes an OS call.

### Limits

- Stack: 1736 bytes on x86-64 (return address included), 1728 bytes on ARM64, 1808 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `quic_retry_tag` (`_quic_retry_tag` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `odcid`, `retry`, `scratch`, `tag`.

## Function `quic_expand_label`

Computes HKDF-Expand-Label of RFC 8446 section 7.1 with SHA-256.

### Signature

```
quic_expand_label(secret, label, label_len, context, context_len, length, out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret` | input | 32 bytes |
| `label` | input | `label_len` bytes, without "tls13 " |
| `label_len` | input | u64, at most 32 |
| `context` | input | `context_len` bytes |
| `context_len` | input | u64, at most 32 |
| `length` | input | u64, at most 64 |
| `out` | output | `length` bytes |

### Caller must

- Provide readable secret, label and context spans and writable output
  covering the declared lengths. Any byte alignment is allowed. An empty
  span may have a null address. The four spans may overlap.
- Establish the [target entry conditions](../formal/quic-expand-label.md).
  Keep these spans separate from the private stack and keep writes separate
  from code. Hold the output and stack exclusively. Stabilize the inputs
  until the wrapper has read them.
- Treat addresses, lengths, the stack pointer and return site as public.
  Protect the input bytes, old output, derived bytes and private stack,
  including residual stack contents. Control invocation timing and use of
  the result.

### Function does

- Stages the 32-byte secret and the TLS 1.3 label with the requested
  output length, the `tls13 ` prefix, the supplied label and the context.
- Writes exactly `length` bytes of HKDF-Expand to `out` using the entry
  values. Returns the end pointer `out + length` in the core result
  register and restores the nonvolatile registers.

### Function never

- Writes outside the output and private stack, makes an OS call, invokes
  a callback or leaves pending work.

### Limits

- The wrapper uses 576 bytes on x86-64 including the return address,
  576 bytes on ARM64 and 592 bytes on RISC-V.
- Including callees, reserve 1,440, 1,408 and 1,520 bytes respectively.
  The corresponding modeled instruction bounds are 95,246, 48,667 and
  91,280.

### Reference

- The [Lean reference](../../lean/Reference/QuicExpandLabel.lean) defines
  the byte encoding and output for the linked SHA-256 implementation.
- The [`equal` statements](../formal/quic-expand-label.md) cover the
  result, memory footprint, core ABI, execution bounds and paired traces.

### ABI

- Role: L0.
- Symbol: `quic_expand_label`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- x86-64: the seventh argument `out` is in r10.
- Argument order: `secret`, `label`, `label_len`, `context`, `context_len`, `length`, `out`.

## Function `quic_derive_keys`

Derives the AEAD key, IV and header protection key of a 32-byte traffic secret (RFC 9001 section 5.1).

### Signature

```
quic_derive_keys(secret, keys)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret` | input | 32 bytes |
| `keys` | output | [`PacketKeys`](#type-packetkeys) |

### Returns

- The core result register holds `keys + 48`.

### Caller must

- Supply 32 readable bytes at `secret` and 48 writable bytes at `keys`.
- Keep the output separate from the secret, label bytes and code.
- Keep all buffers separate from the private stack and prevent concurrent writes.
- Align the output to four bytes on RISC-V.
- Treat addresses and the return site as public.
- Protect the secret, old and new keys and residual stack contents.
- Control invocation timing and use of the result.

### Function does

- Expands the traffic secret with three TLS 1.3 labels and empty contexts.
- Writes 16 bytes for `quic key` at offset 0.
- Writes 12 bytes for `quic iv` at offset 16 and clears bytes 28 through 31.
- Writes 16 bytes for `quic hp` at offset 32.
- Restores the core ABI nonvolatile registers.

### Function never

- Writes outside the output and private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- The wrapper uses 96 bytes on x86-64 including the return address,
  96 bytes on ARM64 and 112 bytes on RISC-V.
- Including callees, reserve 1,536, 1,504 and 1,632 bytes respectively.

### Reference

- The [Lean reference](../../lean/Reference/QuicDeriveKeys.lean) defines the 48 output bytes.
- The [`equal` statements](../formal/quic-derive-keys.md) cover the result,
  footprint, core ABI, work bounds and paired traces.

### ABI

- Role: L0.
- Symbol: `quic_derive_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `secret`, `keys`.

## Function `quic_initial_derive`

Derives the Initial keys of a checked connection ID.

### Signature

```
quic_initial_derive(keys, dcid)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | output | [`InitialKeys`](#type-initialkeys) |
| `dcid` | input | [`ConnectionId`](#type-connectionid) of at most 20 bytes |

### Caller must

- Validate the DCID length of zero through 20 bytes and provide a readable 32-byte record.
- Provide a separate writable 96-byte destination. Align both records to eight bytes.
- Supply the [stack and platform resources](../formal/quic-initial-derive.md).

### Function does

- Derives the Initial secret from the QUIC v1 salt and the DCID bytes.
- Writes the 48-byte client packet keys followed by the 48-byte server packet keys.

### Function never

- Changes memory outside the destination and private stack.
- Makes an OS call.

### Limits

- The wrapper uses 400 stack bytes on x86-64 including the return address, 400 on ARM64 and 416 on RISC-V.
- Including callees the bounds are 1,936 bytes on x86-64, 1,904 on ARM64 and 2,048 on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicInitialDerive.lean) specifies all 96 bytes including the IV padding.

### Proofs

- The [`equal` proof](../formal/quic-initial-derive.md) covers the seven calls, memory effects and common traces. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicInitialDeriveX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicInitialDeriveARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicInitialDeriveRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_initial_derive`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `dcid`.
- Returns the address after the output in rax, x0 or a0 and restores the stack and saved registers.

## Function `quic_nonce`

Builds the AEAD nonce of a packet: the IV XOR the packet number (RFC 9001 section 5.3).

### Signature

```
quic_nonce(keys, pn, dst) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | 48-byte [`PacketKeys`](#type-packetkeys) |
| `pn` | input | 8-byte unsigned little-endian packet number |
| `dst` | output | 16 bytes |

### Caller must

- Provide the declared extents at addresses aligned to 8 bytes, with the output disjoint from both inputs, code and the callee's stack.
- Keep inputs and executable bytes stable and own exclusive output access for the call, including across aliases and concurrent accesses. Protect the caller's return context. Keep `PacketKeys`, prior output contents and the resulting nonce private. The caller controls preparation, invocation timing and use of results and clobbers.

### Returns

- `QUIC_OK` (0) for every valid entry.

### Function does

- Copies the first four IV bytes and XORs the 8-byte big-endian packet number into the last eight IV bytes. Writes four zero bytes after the 12-byte nonce.
- Accepts every unsigned 64-bit value, preserving the prior internal contract. RFC 9000 packet numbers occupy the range below 2^62.
- Treats the IV and resulting nonce as secret. Buffer addresses and extents, the packet number, the status and the four zero padding bytes are public. Only the caller-designated private output receives the nonce. The modeled instruction, control-flow and access-address trace is fixed by the public entry addresses and return context. The RISC-V trace includes eight reads from bytes of the output initialized within the call. This describes architectural observations under the target timing model and does not model physical side channels.

### Function never

- Reads the previous output or changes its inputs.
- Calls other functions, accesses resources or makes an OS call.

### Limits

- Modeled retired instructions: 14 on x86-64, 12 on ARM64, 82 on RV64GC.
- Stack footprint: 8 bytes on x86-64 for the saved return address and zero bytes on ARM64 and RV64GC.
- No scratch capacity.

### ABI

- Role: L0.
- Symbol: `quic_nonce`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: input pointers `keys`, `pn`, followed by output pointer `dst`.

### Proofs

The [development baseline record](../formal/quic-nonce.md) identifies the
target runtime premises and the exact linked runners. Each entry registers
proof ID `equal` for the internal L0 core boundary.

| Target | Boundary | Candidate theorem | Expected statement |
|---|---|---|---|
| Linux x86-64 | ELF core | [`Quic.Nonce.X86_64.linux_equal`](../../lean/Proofs/QuicNonceX86Baseline.lean) | [`LinuxExpected`](../../lean/Expected/QuicNonceX86Baseline.lean) |
| Windows x86-64 | PE core | [`Quic.Nonce.X86_64.windows_equal`](../../lean/Proofs/QuicNonceX86Baseline.lean) | [`WindowsExpected`](../../lean/Expected/QuicNonceX86Baseline.lean) |
| macOS x86-64 | Mach-O core | [`Quic.Nonce.X86_64.macos_equal`](../../lean/Proofs/QuicNonceX86Baseline.lean) | [`MacosExpected`](../../lean/Expected/QuicNonceX86Baseline.lean) |
| Linux ARM64 | ELF core | [`Quic.Nonce.ARM64.linux_equal`](../../lean/Proofs/QuicNonceARM64Baseline.lean) | [`LinuxExpected`](../../lean/Expected/QuicNonceARM64Baseline.lean) |
| Windows ARM64 | PE core | [`Quic.Nonce.ARM64.windows_equal`](../../lean/Proofs/QuicNonceARM64Baseline.lean) | [`WindowsExpected`](../../lean/Expected/QuicNonceARM64Baseline.lean) |
| macOS ARM64 | Mach-O core | [`Quic.Nonce.ARM64.macos_equal`](../../lean/Proofs/QuicNonceARM64Baseline.lean) | [`MacosExpected`](../../lean/Expected/QuicNonceARM64Baseline.lean) |
| Linux RV64GC | ELF core | [`Quic.Nonce.RISCV64.linux_equal`](../../lean/Proofs/QuicNonceRVBaseline.lean) | [`LinuxExpected`](../../lean/Expected/QuicNonceRVBaseline.lean) |

## Function `quic_hp_mask`

Computes AES-ECB(hp, sample), the header protection mask (RFC 9001 section 5.4.3).

### Signature

```
quic_hp_mask(hp, sample, mask) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `hp` | input | 16 bytes |
| `sample` | input | 16 bytes |
| `mask` | output | 16 bytes |

### Caller must

- Provide three complete 16-byte buffers with 8-byte alignment. Keep the mask
  disjoint from both inputs. The inputs may overlap each other.
- Keep these buffers live and apply the core calling convention. Keep staging
  addresses, invocation and use of the result within the disclosure policy.
- Keep writable memory separate from the wrapper, AES code and literal pool.
  Protect the resulting mask and stack residue from unauthorized readers.

### Function does

- Passes the sample as the initial counter and one block of zero bytes to
  `crypto_aes128_ctr` with a 40-byte output ByteList.
- Returns `QUIC_OK` with the complete 16-byte AES-128 block. QUIC consumers use
  the first five bytes. The CTR sizing failure maps to `QUIC_BUFFER_TOO_SMALL`
  and preserves the mask. The fixed 40-byte allocation suffices for the call.
- Treats key and sample contents as secret. Buffer addresses and fixed sizes,
  the status and the designated mask output are permitted disclosures.

### Function never

- Makes an OS call or retains a pointer.
- Publishes the mask after a dependency failure.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 208 bytes on RISC-V.
- Including AES, reserve 1624 bytes on x86-64 (return address included), 1616 bytes on ARM64 and 1696 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicHpMask.lean) specifies the complete AES block and its five-byte QUIC prefix.

### Proofs

- The [`equal` proof](../formal/quic-hp-mask.md) covers the nested AES call, all mask bytes, the core ABI and paired traces. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicHpCoreX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicHpCoreARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicHpCoreRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_hp_mask`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `hp`, `sample`, `mask`.

## Function `quic_pn_decode`

Reconstructs the packet number from its truncated value using RFC 9000 Appendix A.3 and the pinned EthLib packet decoder.

### Signature

```
quic_pn_decode(truncated, bits, largest, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `truncated` | input | u64 |
| `bits` | input | u64 |
| `largest` | input | u64 |
| `result` | output | u64 |

### Returns

- `QUIC_OK` when `result` contains the reconstructed packet number.
- `QUIC_INVALID_ARGUMENT` when `bits` is outside {8, 16, 24, 32} or `largest` is neither NONE (all bits set) nor below 2^62.
- `QUIC_INVALID_PACKET` when `truncated` is at least 2^`bits` or reconstruction would give a packet number at or above 2^62.

### Caller must

- Pass pointers to four accessible, naturally aligned, little-endian u64 buffers. The result buffer is disjoint from the three inputs, code and the callee stack.
- Keep the inputs immutable and lend the result buffer exclusively through return. Handle status and result according to the enclosing operation's disclosure policy.

### Function does

- Uses zero as the expected next number when `largest` is NONE and `largest + 1` otherwise. For the four valid bit widths, the EthLib width is respectively 0, 1, 2 or 3.
- Reads all three inputs and writes one output at fixed addresses in a fixed order. It writes zero on either error status. The instruction and memory-access schedule is independent of the three input values.

### Function never

- Calls another function, accesses an OS resource, or leaves pending work.
- Writes outside the result word.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_pn_decode`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `truncated`, `bits`, `largest`, `result`.

### Verification claims

The `equal` baseline covers every 64-bit input, the fixed instruction and
data-access schedule, and return to the registered linked continuation.
The input values and previous result bytes are confidential. The return
status and defined result word are disclosures to the caller, which
controls invocation timing and how it uses those disclosures.

| ISA | Profiles | Expected statement |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicPNDecodeX86Baseline](../../lean/Expected/QuicPNDecodeX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicPNDecodeARM64Baseline](../../lean/Expected/QuicPNDecodeARM64Baseline.lean) |
| RV64GC | Linux | [QuicPNDecodeRVBaseline](../../lean/Expected/QuicPNDecodeRVBaseline.lean) |

[Development evidence and entry premises](../formal/quic-pn-decode.md).

## Function `quic_mask_header`

XORs a header protection mask into a header.

### Signature

```
quic_mask_header(state, width, mask) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Eight bytes. Byte 0 is the first packet byte; bytes 1–4 are the four-byte packet-number window; bytes 5–7 are preserved. |
| `width` | input | Little-endian u64 giving the packet-number length in bytes, 1 through 4. |
| `mask` | input | Eight bytes. Bytes 0–4 carry the header-protection mask. |

### Returns

- `QUIC_OK` on every call meeting the entry requirements.

### Caller must

- Supply eight readable bytes at each 8-byte-aligned argument and make all eight state bytes writable. State is disjoint from the inputs, code, constants and the callee stack.
- Lend the state word exclusively and keep the inputs immutable through return. The caller controls invocation timing and use of the masked state under the enclosing packet operation’s disclosure policy.
- Provide an already determined width between 1 and 4. The caller gathers the first byte and four bytes beginning at the packet-number offset and scatters the first byte and the window on success.

### Function does

- XORs the first byte with mask byte 0 restricted to four low bits for a long header and five for a short header. The first byte's high bit selects the rule.
- XORs exactly the first `width` packet-number-window bytes with the corresponding bytes of the mask. The inactive window bytes and state bytes 5–7 retain their original values.
- Reads three aligned eight-byte arguments and writes one aligned eight-byte state at fixed addresses. The instruction and memory-access schedule is independent of the mask, first byte, packet number and width.

### Function never

- Calls another function, accesses an OS resource, or leaves pending work.
- Writes outside the state word.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_mask_header`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `width`, `mask`.

### Verification claims

The `equal` baseline covers widths 1–4 and all staged state and mask bytes,
including padding. All eight bytes of each input word are confidential.
The public status and address schedule are fixed, and the eight-byte masked
state is returned to the caller. The loaded leaf returns to the continuation
at either registered direct call site.

| ISA | Profiles | Expected statement |
|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicMaskHeaderX86Baseline](../../lean/Expected/QuicMaskHeaderX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicMaskHeaderARM64Baseline](../../lean/Expected/QuicMaskHeaderARM64Baseline.lean) |
| RV64GC | Linux | [QuicMaskHeaderRVBaseline](../../lean/Expected/QuicMaskHeaderRVBaseline.lean) |

[Development evidence and entry premises](../formal/quic-mask-header.md).

## Function `quic_seal`

Protects the packet in buf in place: the sealed frames and the tag after the header, then header protection.

### Signature

```
quic_seal(keys, buf, header_len, payload_len, pn, work) -> length
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | [`PacketKeys`](#type-packetkeys) |
| `buf` | state | the header, its packet number last, then the frames |
| `header_len` | input | u64, at most 256 |
| `payload_len` | input | u64, at most 1504 |
| `pn` | input | u64 |
| `work` | scratch | 3400 bytes at a multiple of 8 |

### Caller must

- Supply `header_len + payload_len + 16` accessible bytes, a nonempty header at least as long as the encoded packet number, and `payload_len + width ≥ 4`. With `offset = header_len - width`, those bounds place the end of the 16-byte sample at `offset + 20 ≤ header_len + payload_len + 16` and bound the four-byte gather and scatter before it.

### Function does

- Returns header_len + payload_len + 16.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_seal`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- It returns the length, not a status.
- Argument order: `keys`, `buf`, `header_len`, `payload_len`, `pn`, `work`.

## Function `quic_unprotect`

Removes the header protection of a packet in place: its first byte and its packet number (RFC 9001 section 5.4).

### Signature

```
quic_unprotect(keys, buf, pn_offset, total, work) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | [`PacketKeys`](#type-packetkeys) |
| `buf` | state | `total` bytes |
| `pn_offset` | input | u64 |
| `total` | input | u64 |
| `work` | scratch | 3400 bytes at a multiple of 8 |

### Returns

- `QUIC_OK`: The header protection is off.
- `QUIC_INVALID_PACKET`: The packet is too short for the sample; `buf` is unchanged.

### Caller must

- Provide a readable 48-byte key record and a writable 3400-byte workspace, each aligned to eight bytes. Provide a readable and writable packet of `total` bytes at any byte alignment. Establish all extents independently of the packet contents.
- Keep these three regions disjoint from each other and from the reserved stack. Give the call exclusive access to writable memory, keep inputs and executable code stable, and satisfy the [core and AES platform requirements](../formal/quic-unprotect.md).
- Treat addresses, packet length and packet-number offset as public. Keep keys, packet data, workspace and stack private. Authenticate the packet before acting on the unmasked bytes.

### Function does

- Checks `total ≥ 20` and `pn_offset ≤ total - 20` before reading the packet. These checks bound both the four-byte gather and scatter and the following 16-byte sample.
- Reads the unmasked width from the two low first-byte bits after XOR with the mask and passes it to the fixed-size masking leaf.
- Both callers reuse the aligned nonce storage after its last use or before its first use. They stage the first byte and the whole four-byte window, including any inactive ciphertext bytes. Scattering the first byte last gives its mask priority even if the offset is zero. A valid QUIC packet has a positive packet-number offset.
- Returns status 3 if the sample does not fit, preserving the packet and workspace. On success, updates the first byte and packet-number bytes, preserving all other packet bytes. Only the last 32 workspace bytes may change.

### Function never

- Makes an OS call, retains a pointer or writes to the key record.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.
- Including nested calls, reserve 1736 bytes on x86-64 including the incoming return address, 1728 on ARM64 and 1824 on RISC-V. The modeled instruction bound is 4,000,500.

### Reference

- The [Lean reference](../../lean/Reference/QuicUnprotect.lean) defines the length check, sample, unmasked width and packet bytes.

### Proofs

- The [`equal` proof](../formal/quic-unprotect.md) covers success, rejection, the core ABI and paired instruction and data-access traces. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicUnprotectX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicUnprotectARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicUnprotectRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_unprotect`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `keys`, `buf`, `pn_offset`, `total`, `work`.

## Function `quic_open`

Decodes the packet number of a packet whose header protection is off, and decrypts its frames in place after the header.

### Signature

```
quic_open(keys, buf, pn_offset, total, largest, work, result) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `keys` | input | [`PacketKeys`](#type-packetkeys) |
| `buf` | state | `total` bytes |
| `pn_offset` | input | u64 |
| `total` | input | u64 |
| `largest` | input | u64: the largest received, or NONE |
| `work` | scratch | 3400 bytes at a multiple of 8 |
| `result` | output | three u64: the packet number, the header length, the payload length |

### Returns

- `QUIC_OK`: The packet opened.
- `QUIC_INVALID_PACKET`: The packet is too short for the sample or the tag, its header or sealed payload is too long for the work area, or its packet number cannot be reconstructed.
- `QUIC_INVALID_ARGUMENT`: `largest` is neither NONE nor below 2^62.
- `QUIC_DECRYPT_FAILED`: The tag does not match.

### Caller must

- Remove the header protection of `buf` first, with quic_unprotect.

### Function does

- Returns a packet-number decode failure before modifying the packet, result or work buffer.
- Decrypts into `work`, and copies the frames into `buf` only on `QUIC_OK`, so a failure leaves `buf` unchanged.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_open`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- x86-64: the seventh argument `result` is in r10.
- Argument order: `keys`, `buf`, `pn_offset`, `total`, `largest`, `work`, `result`.

## Type `ConnectionId`

A QUIC connection ID of 0 to 20 bytes.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `length` | u64 | Bytes of the ID: 0 to 20 |
| 8 | `id` | 24 bytes | The ID, then zero bytes |

### Rules

- Size: 32 bytes.


## Type `PacketKeys`

The keys of one direction of a packet number space.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `key` | 16 bytes | The AES-128-GCM key |
| 16 | `iv` | 16 bytes | The 12-byte IV, then 4 zero bytes |
| 32 | `hp` | 16 bytes | The header protection key |

### Rules

- Size: 48 bytes.


## Type `InitialKeys`

The Initial keys of both directions.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `client` | [`PacketKeys`](#type-packetkeys) | The keys of packets the client sends |
| 48 | `server` | [`PacketKeys`](#type-packetkeys) | The keys of packets the server sends |

### Rules

- Size: 96 bytes.


## Type `PlainPacket`

A packet to protect: its number, its header and its frames.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value |
| 8 | `number` | u64 | The full packet number |
| 16 | `header_off` | u64 | Offset of the header, its truncated packet number last |
| 24 | `header_count` | u64 | Bytes of the header |
| 32 | `payload_off` | u64 | Offset of the frames |
| 40 | `payload_count` | u64 | Bytes of the frames |

### Rules

- Each offset is 48 or more, and each part ends inside `size`.


## Type `OpenRequest`

A protected packet to open.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the value |
| 8 | `pn_offset` | u64 | Where the packet number starts in the packet |
| 16 | `largest` | u64 | The largest packet number received in the space, or NONE |
| 24 | `packet_off` | u64 | Offset of the packet |
| 32 | `packet_count` | u64 | Bytes of the packet |

### Rules

- The packet offset is 40 or more, and the packet ends inside `size`.


## Type `OpenedPacket`

An opened packet: its number, its header and its frames.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes the caller gives |
| 8 | `number` | u64 | The full packet number |
| 16 | `header_off` | u64 | Offset of the header without protection: 48 |
| 24 | `header_count` | u64 | Bytes of the header |
| 32 | `payload_off` | u64 | Offset of the frames: the first multiple of 8 after the header |
| 40 | `payload_count` | u64 | Bytes of the frames |

### Rules

- `size` is at least the packet length + 56.


## Type `PacketScratch`

The work area of `quic_packet_seal` and `quic_packet_open`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the scratch |

### Rules

- Size: at least `QUIC_PACKET_SCRATCH` (5208) bytes, at a multiple of 8.


## Test vectors

- RFC 9001 appendix A
  - File: rfc9001.bin, from [tests/generator/vectors.py](../../tests/generator/vectors.py).
- Generated packets
  - File: packet-generated.bin, from [tests/generator/vectors.py](../../tests/generator/vectors.py).
  - Expected results: the pinned `cryptography` package and the steps of RFC 9001 section 5, checked first against appendix A.

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_initial_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_packet_seal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_packet_open`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_retry_tag`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_expand_label`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_derive_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_initial_derive`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_nonce`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_hp_mask`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_pn_decode`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_mask_header`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_seal`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_unprotect`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_open`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
