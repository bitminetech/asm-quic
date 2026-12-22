# TLS handshake

The TLS 1.3 handshake and key updates.

## Contents

### Functions

- [`quic_rd8`](#function-quic_rd8): reads one byte.
- [`quic_rd16`](#function-quic_rd16): reads a 2-byte big-endian number.
- [`quic_rd24`](#function-quic_rd24): reads a 3-byte big-endian number.
- [`quic_tls_append`](#function-quic_tls_append): adds a handshake message to the transcript.
- [`quic_tls_hash`](#function-quic_tls_hash): hashes the transcript.
- [`quic_hkdf_extract`](#function-quic_hkdf_extract): computes HKDF-Extract.
- [`quic_derive_secret`](#function-quic_derive_secret): computes Derive-Secret.
- [`quic_finished_mac`](#function-quic_finished_mac): computes the MAC of a Finished message.
- [`quic_handshake_keys`](#function-quic_handshake_keys): derives the Handshake keys.
- [`quic_app_keys`](#function-quic_app_keys): derives the 1-RTT keys.
- [`quic_install_keys`](#function-quic_install_keys): installs the keys of a packet number space.
- [`quic_next_rx_keys`](#function-quic_next_rx_keys): derives the receive keys of the next key phase.
- [`quic_key_update`](#function-quic_key_update): moves to the next key phase.
- [`quic_crypto_out`](#function-quic_crypto_out): sends a handshake message.
- [`quic_key_share`](#function-quic_key_share): makes our key share.
- [`quic_shared`](#function-quic_shared): computes the ECDHE shared secret.
- [`quic_cert_message`](#function-quic_cert_message): writes our Certificate message.
- [`quic_cv_message`](#function-quic_cv_message): writes our CertificateVerify message.
- [`quic_cv_put`](#function-quic_cv_put): builds what a CertificateVerify signs.
- [`quic_fin_message`](#function-quic_fin_message): writes a Finished message.
- [`quic_tp_int`](#function-quic_tp_int): writes one integer transport parameter.
- [`quic_tp_write`](#function-quic_tp_write): writes our transport parameters.
- [`quic_cid_is`](#function-quic_cid_is): compares bytes with a connection ID.
- [`quic_tp_read`](#function-quic_tp_read): reads the transport parameters of the peer.
- [`quic_client_hello`](#function-quic_client_hello): sends our ClientHello.
- [`quic_tls_start`](#function-quic_tls_start): starts the handshake of a client.
- [`quic_on_server_hello`](#function-quic_on_server_hello): takes a ServerHello or a HelloRetryRequest.
- [`quic_message_hash`](#function-quic_message_hash): replaces ClientHello1 in the transcript.
- [`quic_on_ee`](#function-quic_on_ee): takes EncryptedExtensions.
- [`quic_alpn_libp2p`](#function-quic_alpn_libp2p): checks an ALPN list.
- [`quic_sigalgs_ok`](#function-quic_sigalgs_ok): checks a signature_algorithms list.
- [`quic_on_cr`](#function-quic_on_cr): takes a CertificateRequest.
- [`quic_on_cert`](#function-quic_on_cert): takes the Certificate of the peer.
- [`quic_peer_id_ok`](#function-quic_peer_id_ok): checks the peer ID the dialer named.
- [`quic_on_cv`](#function-quic_on_cv): takes the CertificateVerify of the peer.
- [`quic_on_fin`](#function-quic_on_fin): takes the Finished of the peer.
- [`quic_client_finish`](#function-quic_client_finish): ends the handshake of a client.
- [`quic_on_client_hello`](#function-quic_on_client_hello): takes a ClientHello.
- [`quic_server_hello`](#function-quic_server_hello): sends a ServerHello or a HelloRetryRequest.
- [`quic_server_flight`](#function-quic_server_flight): sends the server flight.
- [`quic_tls_message`](#function-quic_tls_message): takes one handshake message of the peer.
- [`quic_append_in`](#function-quic_append_in): adds a message of the peer to the transcript.
- [`quic_handshake_complete`](#function-quic_handshake_complete): completes the TLS handshake.
- [`quic_tls_feed`](#function-quic_tls_feed): takes the complete handshake messages of a space.
- [`quic_crx_compact`](#function-quic_crx_compact): moves untaken CRYPTO data to the start of its block.
- [`quic_maybe_key_update`](#function-quic_maybe_key_update): starts a key update when one is due.
- [`quic_phase_start`](#function-quic_phase_start): starts a key phase.

## Spec

- Document: [RFC 9001](https://www.rfc-editor.org/rfc/rfc9001) section 4 and [RFC 8446](https://www.rfc-editor.org/rfc/rfc8446).
- Document: [tls/tls.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/tls/tls.md), libp2p/specs at commit c750236.
- Section: the TLS 1.3 handshake of the libp2p TLS profile: TLS_AES_128_GCM_SHA256, x25519 and secp256r1 with HelloRetryRequest, ecdsa_secp256r1_sha256 signed and ed25519 accepted, the ALPN "libp2p", mutual authentication, key updates.

## Function `quic_rd8`

Reads a bounded one-byte wire field.

### Signature

```
quic_rd8(p, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | wire bytes |
| `available` | input | 8-byte unsigned accessible byte count, little endian |
| `out` | output | 8-byte unsigned integer, little endian |

### Returns

- `0` when the value was written.
- `2` when the wire field is truncated.

### Caller must

- Supply the accessible extent of the unvalidated bytes at `p` through `available`.
- Provide eight readable bytes at `available` and eight writable bytes at `out`.
- Align all argument bases to 8 bytes and keep `out` disjoint from both input buffers, code, constants and the callee's stack.
- Treat argument addresses, the accessible extent and the return target as public for the local trace guarantee. Keep preparation, invocation and use of the decoded byte within the caller's disclosure policy.

### Function does

- With a nonzero extent, read the first byte and write its unsigned value to `out`.
- With zero extent, leave `out` unchanged.
- The wire byte may be confidential. The decoded value is disclosed through the designated output buffer.

### Function never

- Reads the wire buffer on the truncated path.
- Retains pointers or makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 including the return address, 0 bytes on ARM64, and 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol `quic_rd8` is local to its object.
- Follow the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `p`, `available`, `out`.
- TLS parser call sites check the original cursor against the independently established end before copying one byte to aligned frame storage. They advance the original cursor only on success and map failure to the parser's existing decode error or unsuccessful ALPN result.

### Reference

- The [bounds adapter](../../lean/Reference/QuicRd8.lean) defines truncation and status and uses [EthLib `ByteOrder.ofBE` at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) for the successful result.

### Proofs

- Proof ID `equal` has target-qualified baseline statements for Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicRd8X86Baseline.lean) and [ARM64](../../lean/Expected/QuicRd8ARM64Baseline.lean), and for Linux on [RISC-V](../../lean/Expected/QuicRd8RVBaseline.lean).
- The [baseline registration](../formal/quic-rd8.md#registered-section-8-baseline) identifies each theorem, the seven linked development runners and the runtime premises.

### Test vectors

- The [focused Linux vectors](../../tests/runner/rd8_linux.c) cover every byte value, zero extent, output guard words, and all nine parser call sites at each wire alignment modulo eight. The expected values follow the one-byte base-256 definition and the TLS vector layouts.

## Function `quic_rd16`

Reads a bounded 2-byte big-endian wire field.

### Signature

```
quic_rd16(p, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | wire bytes |
| `available` | input | 8-byte unsigned accessible byte count, little endian |
| `out` | output | 8-byte unsigned integer, little endian |

### Returns

- `0` when the value was written.
- `2` when the wire field is truncated.

### Caller must

- Supply the accessible extent of the unvalidated bytes at `p` through `available`.
- Provide eight readable bytes at `available` and eight writable bytes at `out`.
- Align all argument bases to 8 bytes and keep `out` disjoint from both input buffers, code, constants and the callee's stack.

### Function does

- With at least two available bytes, read exactly the first two wire bytes and write the decoded value to `out`.
- With fewer than two available bytes, leave `out` unchanged.
- Treat addresses, the byte count and the return target as public. The first two wire bytes may be secret and the decoded output is the permitted disclosure.

### Function never

- Reads wire bytes on the truncated path.
- Retains pointers or makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 (return address included), 0 bytes on ARM64, and 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol `quic_rd16` is local to its object.
- Follow the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `p`, `available`, `out`.
- Callers check the public remaining extent before copying exactly two bytes from the possibly unaligned cursor to aligned staging. They advance the cursor only on success. Each caller keeps its existing error path.

### Reference

- [Lean reference](../../lean/Reference/QuicRd16.lean) applies ETHLIB `ByteOrder.ofBE` to the two wire bytes at revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
- [Development verification](../formal/quic-rd16.md) records the fetched proofs, linked caller checks and runtime exercises.

### Proofs

- Proof ID `equal` has target-qualified baseline statements for Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicRd16X86Baseline.lean) and [ARM64](../../lean/Expected/QuicRd16ARM64Baseline.lean), and for Linux on [RISC-V](../../lean/Expected/QuicRd16RVBaseline.lean).
- The [baseline registration](../formal/quic-rd16.md#registered-section-8-baseline) records all seven development runner identities, theorem names and runtime premises.

## Function `quic_rd24`

Reads a bounded 3-byte big-endian wire field.

### Signature

```
quic_rd24(p, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | wire bytes |
| `available` | input | 8-byte unsigned accessible byte count, little endian |
| `out` | output | 8-byte unsigned integer, little endian |

### Returns

- `0` when the value was written.
- `2` when the wire field is truncated.

### Caller must

- Supply the accessible extent of the unvalidated bytes at `p` through `available`.
- Provide eight readable bytes at `available` and eight writable bytes at `out`.
- Align all argument bases to 8 bytes and keep `out` disjoint from both input buffers, code, constants and the callee's stack.

### Function does

- With at least three available bytes, read exactly the first three wire bytes and write the decoded value to `out`.
- With fewer than three available bytes, leave `out` unchanged.
- Treat addresses, the byte count and the return target as public. The first three wire bytes may be secret and the decoded output is the permitted disclosure.

### Function never

- Reads wire bytes on the truncated path.
- Retains pointers or makes an OS call.

### Limits

- Stack of its own is 8 bytes on x86-64 (return address included), 0 bytes on ARM64, and 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol `quic_rd24` is local to its object.
- Follow the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `p`, `available`, `out`.
- Both `quic_on_cert` calls check the remaining wire extent before copying three bytes from the possibly unaligned cursor into an aligned input buffer. They advance the wire cursor only on success and map truncation to the existing decode alert.

### Reference

- The [local bounds adapter](../../lean/Reference/QuicRd24.lean) defines truncation and status. The [three-byte adapter](../../lean/Reference/QuicGet24.lean) reuses [EthLib `ByteOrder.ofBE` at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Base/ByteOrder.lean) for successful decoding.

### Proofs

- `equal` applies the [section 8 baseline](../../lean/Expected/QuicRd24Contract.lean) at the L0 core boundary. The registered expected statements cover [Linux, Windows and macOS x86-64](../../lean/Expected/QuicRd24X86Baseline.lean), [Linux, Windows and macOS ARM64](../../lean/Expected/QuicRd24ARM64Baseline.lean) and [Linux RV64GC](../../lean/Expected/QuicRd24RVBaseline.lean).
- The [baseline registration](../formal/quic-rd24.md#registered-section-8-baseline) records the seven theorem names, linked development builds and runtime premises.

### Test vectors

- The [focused Linux vectors](../../tests/runner/rd24_linux.c) cover the byte-order and extent rules, both certificate-parser call sites, and every alignment of the wire cursor modulo 8. Expected results come from the positional base-256 definition and the TLS Certificate message layout.

## Function `quic_tls_append`

Adds complete handshake message bytes to the bounded transcript.

### Signature

```
quic_tls_append(transcript, source_base, input) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `transcript` | state | Aligned 8-byte little-endian used count followed by 7,440 bytes |
| `source_base` | input | Base of an independently established readable byte window, aligned to 8 bytes |
| `input` | input extent and cursor | Aligned 16-byte descriptor with the little-endian message byte count at byte 0 and the little-endian source offset at byte 8 |

### Returns

- `0` on success.
- `BUFFER_TOO_SMALL` (1) when the used count exceeds 7,440 or the message exceeds the remaining capacity.

### Caller must

- Provide the complete readable descriptor and the complete readable and writable transcript extent.
- Keep the entire transcript extent disjoint from the full source window, the descriptor, code, constants and the callee stack.
- Keep the input spans stable and give the callee exclusive transcript access until return.
- Validate message framing and check handshake ordering before calling. For HelloRetryRequest, validate the retry and replace the transcript prefix with the synthetic `message_hash` first.
- Establish the complete accessible window from the caller-owned allocation or constant. Prove the offset plus count fits that extent and the cursor calculation has no address wrap. The resulting cursor may be unaligned.

### Function does

- Check the used count and available room before computing the total.
- Copy the complete message into the room and publish the new used count on success.
- Preserve old live bytes, remaining unused bytes and every byte outside the declared writes.
- Preserve the complete transcript on failure. The TLS dispatcher and output path translate status 1 to `TLS_ERR + ALERT_INTERNAL`.

### Function never

- Read message bytes or write transcript bytes after rejecting the length.
- Borrow or retain buffers after return, call another routine, or invoke an operating-system operation.

### Effects

- All writes fall within the borrowed transcript and complete before return.

### Limits

- Own stack is 8 bytes on x86-64 including the return address and 0 bytes on ARM64 and RISC-V.
- The instruction bound is 16 plus four instructions per byte on ARM64, 15 plus six per byte on x86-64, and 16 plus six per byte on RISC-V.

### ABI

- Role: L0.
- Symbol `quic_tls_append` is local to its object.
- Argument order is `transcript`, `source_base`, `input`, using the common core ABI.

### Reference

- The [bounded transcript reference](../../lean/Reference/QuicTlsAppend.lean) agrees with [ETHLIB Transcript.append](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Transcript.lean) after caller handling of validation and retry. The [Lean bridge](../../lean/Proofs/QuicTlsAppendReference.lean) includes both ordinary append and the synthetic retry prefix.

### Proof claims

The `equal` claim covers the ARM64 and x86-64 Linux, macOS and Windows
profiles and the RV64 Linux profile. The development build, entry
assumptions and replay are recorded in the
[verification evidence](../formal/quic-tls-append.md).

| Targets | Expected `equal` statement |
|---|---|
| ARM64 Linux, macOS and Windows | [`ARM64.{Linux,Macos,Windows}AlignedExpected`](../../lean/Expected/QuicTlsAppendARM64Aligned.lean) |
| x86-64 Linux, macOS and Windows | [`X86_64.{Linux,Macos,Windows}AlignedExpected`](../../lean/Expected/QuicTlsAppendX86_64Aligned.lean) |
| RV64 Linux | [`RISCV64.LinuxAlignedExpected`](../../lean/Expected/QuicTlsAppendRISCV64Aligned.lean) |

## Function `quic_tls_hash`

Hashes the transcript.

### Signature

```
quic_tls_hash(tls) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tls` | State | TLS block |

### Caller must

- Supply an 8-byte-aligned TLS block with independently accessible extents for
  the transcript ByteList and writable digest. The transcript has a 24-byte
  header, space for 7,440 bytes, and a byte count from zero through 7,440.
- Keep the transcript, digest, active stack and code mapped until return. Give
  the invocation exclusive ownership of the digest and its stack. Concurrent
  invocations use disjoint writable regions and do not mutate shared input.
- Treat the transcript length, code and buffer addresses, SP, and return
  location as public. Keep the payload, saved registers, scratch and prior
  digest private. The TLS owner controls preparation, invocation timing and
  disclosure of the resulting digest.

### Function does

- Hashes the count bytes at TLS offset 728. The ByteList header at offset 704
  records size 7,464, data offset 24 and the current count.
- Writes the 32 digest bytes at TLS offset 616 and returns zero. All other
  TLS bytes, including unused transcript room, stay unchanged.

### Function never

- Makes an OS call, invokes callbacks, or publishes queued work.

### Limits

- Own stack usage is 96 bytes on x86-64 including the SHA call return word,
  96 bytes on ARM64, and 112 bytes on RISC-V. The caller plus SHA callee
  requires 600, 512, and 592 bytes, respectively. The x86-64 caller also
  reads its incoming return word.
- The caller retires 18 instructions on x86-64, 17 on ARM64 and 32 on
  RISC-V. At the maximum transcript length of 7,440 bytes, the entire
  invocation, including SHA-256, stays within 610,000 instructions.
  The same bound covers every shorter admitted transcript.

### Reference

- The transcript digest uses [EthLib `Sha256.hash32`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Cryptography/Hash/Sha256.lean).
- The [`equal` proof](../formal/quic-tls-hash.md) covers linked execution,
  access bounds and paired observations.

### ABI

- Role: L0.
- Symbol: `quic_tls_hash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `tls`.

## Function `quic_hkdf_extract`

Computes HKDF-Extract.

### Signature

```
quic_hkdf_extract(salt, ikm, out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `salt` | input | 32 bytes, or 0 for 32 zero bytes |
| `ikm` | input | 32 bytes, or 0 for 32 zero bytes |
| `out` | output | 32 bytes |

### Caller must

- Provide 32 readable bytes for each nonzero input and 32 writable bytes
  aligned to eight for `out`. The input addresses may have any byte
  alignment. The three spans may overlap.
- Provide the [target entry conditions](../formal/quic-hkdf-extract.md),
  including a private stack, stable code and mappings. Keep all three
  spans separate from the stack and separate writable data from code.
  Prevent concurrent access to the output and stack, and keep inputs stable
  through staging.
- Treat addresses, including nullness, the stack pointer and return site as
  public. Keep the input bytes, prior output, derived key and stack private.
  The TLS owner controls setup, invocation timing and use of the derived key.

### Function does

- Reads both inputs before writing the output. Each null argument independently
  denotes 32 zero bytes.
- Writes the 32 bytes of HKDF-Extract with SHA-256 to `out`, returns zero
  and restores the core ABI registers. The private stack may retain secrets.

### Function never

- Writes outside the destination and private stack, invokes callbacks,
  makes an OS call or publishes work.

### Limits

- Own stack usage is 384 bytes on x86-64 including the incoming return
  address, 384 bytes on ARM64 and 400 bytes on RISC-V.
- Including nested calls, reserve 1,232, 1,200 and 1,312 bytes respectively.
  The corresponding modeled instruction bounds are 21,259, 21,939 and 22,151.

### Reference

- The [Lean reference](../../lean/Reference/QuicHkdfExtract.lean) uses the
  pinned EthLib HKDF implementation.
- The [`equal` statements](../formal/quic-hkdf-extract.md) cover linked
  execution, the exact output, memory and ABI effects and paired traces.

### ABI

- Role: L0.
- Symbol: `quic_hkdf_extract`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `salt`, `ikm`, `out`.

## Function `quic_derive_secret`

Computes Derive-Secret of RFC 8446 section 7.1 with the transcript hash as it is.

### Signature

```
quic_derive_secret(secret, label, label_len, out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret` | input | 32 bytes |
| `label` | input | `label_len` bytes |
| `label_len` | input | u64 |
| `out` | output | 32 bytes |

### Returns

- The address immediately after the 32 output bytes, modulo 2^64.

### Caller must

- Supply an eight-byte-aligned TLS block of at least 8,168 bytes. Its 7,464-byte transcript ByteList at offset 704 must be valid with at most 7,440 payload bytes.
- Provide 32 readable secret bytes, zero to 32 readable label bytes and 32 writable output bytes. An empty label may use a null pointer. The output may overlap the secret or label.
- Keep all three spans separate from the writable 32-byte digest at TLS offset 616. Keep the private stack separate from the buffers and TLS block, and protect all code from writes.
- Establish the [entry conditions](../formal/quic-derive-secret.md) and protect the TLS state, output and private stack from concurrent access.

### Function does

- Calls `quic_tls_hash` on the current transcript and stores the digest at TLS offset 616.
- Calls `quic_expand_label` with the entry secret and label and the new digest as context. Writes exactly 32 bytes at `out`.

### Function never

- Writes outside the stack, digest and output.
- Returns an error, invokes a callback, makes an OS call or retains any buffer.

### Limits

- The wrapper uses 96 bytes on x86-64 including the return address, 96 on ARM64 and 112 on RISC-V.
- Including nested calls, allow 1,536 bytes on x86-64, 1,504 on ARM64 and 1,632 on RISC-V. Execution takes at most 710,000 modeled instructions.

### ABI

- Role: L0.
- Symbol: `quic_derive_secret`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `secret`, `label`, `label_len`, `out`.

### Reference

- [Derive-Secret on the entry transcript](../../lean/Reference/QuicDeriveSecret.lean)

### Proofs

- [`equal` for all seven targets](../formal/quic-derive-secret.md) covers both calls, the digest and derived bytes, the preserved frame, return pointer and matching public traces.

## Function `quic_finished_mac`

Computes the MAC of a Finished message.

### Signature

```
quic_finished_mac(secret, out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `secret` | input | 32 bytes: a handshake traffic secret |
| `out` | output | 32 bytes |

### Caller must

- Provide a readable secret and writable output, each 32 bytes. Keep the output separate from the digest at TLS offset 616. On ARM64 and RISC-V align the output to eight bytes.
- Supply an eight-byte aligned TLS block of at least 8,168 bytes with the transcript header at offset 704. Its three words give capacity 7,464, data offset 24 and length at most 7,440.
- Provide a private stack separate from the buffers, the linked routines and the eight-byte `finished` literal. Keep the buffers and code stable except for the specified writes.
- Treat the pointers, stack and return addresses and transcript length as public. The secret and transcript contents may differ across runs.

### Function does

- Takes finished_key = HKDF-Expand-Label(secret, "finished", "", 32).
- Writes the 32-byte transcript hash at TLS offset 616 and HMAC-SHA256(finished_key, the transcript hash) to `out`.
- Returns zero.

### Function never

- Writes outside the digest, output and private stack.
- Makes an OS call.

### Limits

- Stack of its own: 384 bytes on x86-64 (return address included), 384 bytes on ARM64, 400 bytes on RISC-V.
- Including callees, the stack bounds are 1,824 bytes on x86-64, 1,792 bytes on ARM64 and 1,920 bytes on RISC-V.
- The transcript holds up to 7,440 bytes. Keep the output separate from the secret, TLS block, stack and code.

### Reference

- The [Lean reference](../../lean/Reference/QuicFinishedMac.lean) defines the key expansion, transcript digest and Finished MAC.

### Proofs

- The [`equal` claim](../formal/quic-finished-mac.md) covers all four calls, both outputs and the common observation trace. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicFinishedMacX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicFinishedMacARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicFinishedMacRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_finished_mac`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `secret`, `out`.

## Function `quic_handshake_keys`

Derives the handshake secret and the Handshake keys of both directions after ServerHello.

### Signature

```
quic_handshake_keys()
```

### Caller must

- Supply an aligned TLS block with a 32-byte ECDHE shared secret and a valid transcript through ServerHello. Limit the transcript to 7,440 bytes.
- Supply a separate connection with role 0 or 1. Reserve the outputs and private stack for this call and exclude concurrent changes to inputs.
- Treat pointers, role and transcript length as public. Protect the shared secret, intermediate values, outputs and stack contents.
- Meet the [platform entry conditions](../formal/quic-handshake-keys.md).

### Function does

- Extracts the handshake secret into TLS offset 88 using the no-PSK salt and the shared secret at offset 56.
- Writes the client and server handshake traffic secrets at TLS offsets 120 and 152 and the transcript digest at offset 616.
- Sets the low two bits of the flags word at connection offset 840 and installs the receive and transmit records at offsets 1112 and 1160 in role order.
- Expands the handshake secret with the label `derived` and the empty transcript digest, then replaces that intermediate value at TLS offset 184 with the master secret.

### Function never

- Writes outside these outputs and the private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- The wrapper uses 96 bytes on x86-64 including the return address, 96 bytes on ARM64 and 112 bytes on RISC-V.
- Including callees, the stack bounds are 1,728 bytes on x86-64, 1,696 bytes on ARM64 and 1,856 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicHandshakeKeys.lean) computes both extractions, the transcript digest, traffic secrets, flags and installed keys.

### Proofs

- The [`equal` claim](../formal/quic-handshake-keys.md) covers all six nested calls. Its expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicHandshakeKeysX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicHandshakeKeysARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicHandshakeKeysRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_handshake_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1 and the TLS block in x20, rbp, s2.
- Returns zero in x0, rax or a0 and restores the saved registers and stack pointer.

## Function `quic_app_keys`

Derives the application traffic secrets and the 1-RTT keys once the server Finished is in the transcript.

### Signature

```
quic_app_keys()
```

### Caller must

- Supply a connection with role 0 or 1 and a disjoint TLS block containing the 32-byte master secret and a valid transcript through the server Finished.
- Keep the transcript length at most 7,440 bytes. Reserve the writable regions listed below and the private stack. Exclude concurrent writes to inputs and concurrent access to outputs and scratch space.
- Treat addresses, role and transcript length as public. Protect the secret material, scratch registers and residual stack contents.
- Meet the [platform entry conditions](../formal/quic-app-keys.md).

### Function does

- Writes the transcript digest at TLS offset 616 and the client and server application traffic secrets at connection offsets 1832 and 1864.
- Sets bits 0 and 1 of the flags word at connection offset 1336. Installs the receive and transmit keys at offsets 1608 and 1656 in role order.
- Writes the next receive keys at offset 1896, retaining the current receive header protection key.

### Function never

- Writes outside these outputs and the private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- The wrapper uses 96 bytes on x86-64 including the return address, 96 bytes on ARM64 and 112 bytes on RISC-V.
- Including callees, the stack bounds are 1,808 bytes on x86-64, 1,776 bytes on ARM64 and 1,936 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicAppKeys.lean) derives both application traffic secrets and computes the current and next key material.

### Proofs

- The [`equal` claim](../formal/quic-app-keys.md) covers the linked wrapper and all four calls. Its expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicAppKeysX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicAppKeysARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicAppKeysRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_app_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.

## Function `quic_install_keys`

Installs the keys of a packet number space.

### Signature

```
quic_install_keys(space, client_secret, server_secret)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | input | u64: 0 Initial, 1 Handshake, 2 Application |
| `client_secret` | input | 32 bytes |
| `server_secret` | input | 32 bytes |

### Caller must

- Supply a connection with role 0 (client) or 1 (server) and a valid space index.
- Provide two readable 32-byte secrets and a writable packet number space. Keep the flags and key output separate from the secrets, role, linked labels and stack.
- Prevent concurrent access to the writable regions and concurrent changes to inputs.
- Treat the role, index, addresses and invocation site as public. Protect secrets, keys and residual stack contents and control invocation timing and use of results.
- Meet the [platform entry conditions](../formal/quic-install-keys.md), including aligned word accesses on RISC-V.

### Function does

- Writes the peer's 48-byte receive keys at offset 272 in the selected space and the local send keys at offset 320.
- Sets the low two flag bits and preserves every other flag bit.
- Returns the address just past the send keys at offset 368.

### Function never

- Writes outside the key slots, flags and private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including callees, the stack bounds are 1,632 bytes on x86-64, 1,600 bytes on ARM64 and 1,744 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicInstallKeys.lean) selects the two traffic secrets and computes the keys and flags.

### Proofs

- The [`equal` claim](../formal/quic-install-keys.md) covers the linked wrapper and both calls. Its expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicInstallKeysX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicInstallKeysARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicInstallKeysRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_install_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1.
- Argument order: `space`, `client_secret`, `server_secret`.

## Function `quic_next_rx_keys`

Derives the receive keys of the next key phase (RFC 9001 section 6).

### Signature

```
quic_next_rx_keys()
```

### Caller must

- Supply a connection with role 0 (client) or 1 (server), readable application traffic secrets and the current receive header protection key.
- Reserve 48 writable bytes at connection offset 1896. Keep the connection separate from the stack and the output separate from the linked labels.
- Prevent concurrent writes to inputs and concurrent access to the output and private stack.
- Treat the role, addresses and invocation site as public. Protect secrets, key bytes, scratch registers and residual stack contents.
- Meet the [platform entry conditions](../formal/quic-next-rx-keys.md).

### Function does

- Expands the peer's application traffic secret with the label `quic ku` and an empty context.
- Writes the next receive key, IV, four zero padding bytes and the current receive header protection key at offsets 1896, 1912, 1924 and 1928.

### Function never

- Writes outside the output and private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 192 bytes on RISC-V.
- Including callees, the stack bounds are 1,712 bytes on x86-64, 1,680 bytes on ARM64 and 1,824 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicNextRxKeys.lean) selects the peer secret, derives the key and IV and retains the previous header protection key.

### Proofs

- The [`equal` claim](../formal/quic-next-rx-keys.md) covers the linked wrapper and both calls. Its expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicNextRxKeysX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicNextRxKeysARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicNextRxKeysRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_next_rx_keys`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1.

## Function `quic_key_update`

Moves to the next key phase (RFC 9001 section 6).

### Signature

```
quic_key_update()
```

### Caller must

- Supply an eight-byte aligned connection with role and key phase each equal to 0 or 1. Both application traffic secrets, the current and next receive keys and the send header protection key must be initialized.
- Keep the connection separate from the private stack. Reserve the writable ranges listed in the [memory contract](../../lean/Expected/QuicKeyUpdateMemory.lean) and keep them separate from code and labels.
- Prevent concurrent access to private state. Treat the role, addresses and invocation site as public. Protect key material, scratch registers and residual stack contents.
- Meet the [platform entry conditions](../formal/quic-key-update.md).

### Function does

- Copies the current receive keys to the previous slot and promotes the next receive keys.
- Advances both traffic secrets with `quic ku`, derives new send keys for the local role and prepares the next receive keys for the peer. Preserves the header protection key for each direction.
- Toggles the phase bit, sets the receive phase packet number to the all-ones sentinel and clears the sent count.

### Function never

- Writes outside the connection's key and phase fields and the private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.
- Including callees, the stack bounds are 1,856 bytes on x86-64, 1,824 bytes on ARM64 and 1,984 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicKeyUpdate.lean) computes the updated secrets, four key slots and phase counters.

### Proofs

- The [`equal` claim](../formal/quic-key-update.md) covers all eight calls and the return. Its expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicKeyUpdateX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicKeyUpdateARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicKeyUpdateRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_key_update`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1.

## Function `quic_crypto_out`

Sends a handshake message.

### Signature

```
quic_crypto_out(state, msg, request) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | state | Complete QUIC state with its heap and live connection |
| `msg` | input | Encoded TLS message of `n` bytes |
| `request` | input | Three little-endian u64 words giving the send slot offset, transcript count offset and `n` |

### Caller must

- All three pointers are eight-byte aligned. Both inputs remain readable for the call and are disjoint from state. The inputs may overlap each other.
- Both offsets are relative to the beginning of state. The first addresses the three words at `SP_CTX` of the selected space in the live connection. The second addresses `T_LEN` in its live TLS allocation, followed by 7440 transcript bytes.
- The slot lies between the fixed state header and the heap. A nonzero `SP_CTX` points to a distinct live heap payload with 4080 writable bytes. The heap satisfies the entry requirements of `quic_heap_alloc`.
- The caller validates the handshake encoding and installs the synthetic message hash first when processing a retry. This helper treats the message as bytes.

### Function does

- Returns 1 if the message would overflow either buffer, including when an existing count already exceeds its capacity. A zero send pointer means the send buffer is empty regardless of stale counts.
- If the send pointer is zero and both appends fit, requests 4080 bytes from `quic_heap_alloc`. Returns 2 if no block is available. On success, installs the new payload offset and resets the sent offset to zero.
- Appends the message to the transcript through `quic_tls_append` and to the selected CRYPTO send buffer. Updates both byte counts and returns 0. An existing send buffer keeps its sent offset.
- Both failures leave state unchanged. The four callers translate either failure into the TLS internal error alert.

### Function never

- Makes an OS call or retains either input pointer.

### Limits

- Own stack use is 80 bytes on x86-64 including the return address, 112 bytes on ARM64 and 128 bytes on RISC-V. Reserve additional stack for the larger of the two callees.

### ABI

- Role: L0.
- Symbol: `quic_crypto_out`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `msg`, `request`.

### Reference

The [local reference](../../lean/Reference/QuicCryptoOut.lean) combines the heap and transcript operations with the send slot layout above. The [transcript lemma](../../lean/Proofs/QuicCryptoOutMath.lean) connects a successful append to ETHLIB for validated messages.

### Proofs

The [`equal` requirements](../../lean/Expected/QuicCryptoOutMachine.lean) cover first return, state, stack, ABI and public observations for all seven targets. The [proof notes](../formal/quic-crypto-out.md) describe code binding, both callees and the [test vectors](../../tests/verification/quic_crypto_out_vectors.c).

## Function `quic_key_share`

Makes our key share.

### Signature

```
quic_key_share(group, dst) -> next
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `group` | input | u64: x25519 (0x1D) or secp256r1 (0x17) |
| `dst` | output | 32 or 65 bytes |

### Function does

- Draws a new private key into the TLS block.
- Writes the X25519 key of 32 bytes or the P-256 point of 65 bytes, and returns `dst` after it.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_key_share`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `group`, `dst`.

## Function `quic_shared`

Computes the ECDHE shared secret.

### Signature

```
quic_shared(key, n) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `key` | input | the peer key share |
| `n` | input | u64 |

### Function does

- Puts the shared secret of our key and the peer key for the group into the TLS block.
- Returns 0, or the alert error when the key has the wrong length or is not valid.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 192 bytes on x86-64 (return address included), 192 bytes on ARM64, 208 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_shared`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `key`, `n`.

## Function `quic_cert_message`

Writes a TLS 1.3 Certificate message containing one certificate, an empty request context and no extensions.

### Signature

```
quic_cert_message(cert, request, dst, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cert` | input | Opaque certificate bytes |
| `request` | input | Certificate message request |
| `dst` | output | Packet byte buffer |
| `written` | output | 8-byte unsigned wire length |

### Returns

- `0` when the complete message fits and was written.
- `1` (`BUFFER_TOO_SMALL`) when a valid request needs more space after the destination offset.
- `2` when the count is zero, exceeds 512, exceeds the source extent, or the offset exceeds the destination extent.

### Caller must

- Provide four 8-byte aligned buffer bases, a 32-byte request and an 8-byte length result.
- Provide accessible source and destination extents established independently of the requested certificate count and destination offset.
- Keep both output regions disjoint from each other, the input regions, code and stack.
- Keep the input bytes stable and lend exclusive output access until return.

### Function does

- Writes exactly `13 + count` bytes at the destination offset and publishes that length on success.
- Preserves packet bytes outside the message.
- Preserves both outputs byte-for-byte on failure.

### Function never

- Interprets the certificate bytes or validates their DER structure.
- Reads the pre-call outputs.
- Calls another function or retains borrowed pointers.

### Limits

- The certificate count is 1–512 bytes.
- The sufficient capacity is the destination offset plus the certificate count plus 13 bytes.
- The leaf uses 8 bytes of stack for the x86-64 return address and zero stack bytes on ARM64 and RV64.
- The instruction bound is 64 plus 4 instructions per certificate byte on ARM64 and 64 plus 6 per byte on x86-64 and RV64.

### ABI

- Role: L0.
- Symbol is `quic_cert_message`, local to its object.
- Convention is the core ABI for each ISA.
- Argument order is `cert`, `request`, `dst`, `written`.

### Reference

- [ETHLIB Certificate wire encoder bridge](../../lean/Reference/QuicCertMessage.lean).

### Proofs

- The ARM64 `equal` proofs compare the linked leaf with the ETHLIB encoder and establish the stack, memory, ABI and public-trace requirements for Linux, macOS and Windows. [ARM64 proofs](../../lean/Proofs/QuicCertMessageARM64.lean).
- The registered x86-64 and RV64 statements specify the same requirements for their linked images. [x86-64 statements](../../lean/Expected/QuicCertMessageX86_64.lean) · [RV64 statements](../../lean/Expected/QuicCertMessageRISCV64.lean).

## Type `Certificate message request`

The fixed-size input record holds four unsigned little-endian 8-byte words.

### Layout

| Offset | Field | Meaning |
|---|---|---|
| 0 | `count` | Number of certificate bytes from the source base |
| 8 | `source_extent` | Accessible bytes from the source base |
| 16 | `destination_offset` | Byte offset within the aligned packet base |
| 24 | `destination_extent` | Accessible bytes from the packet base |

### Rules

- The record's alignment is 8 bytes and its extent is 32 bytes.
- The destination offset permits any byte alignment inside the packet extent.
- Counts, extents, offsets and addresses are public. The certificate bytes do not affect control flow or accessed addresses.

## Function `quic_cv_message`

Writes our CertificateVerify message.

### Signature

```
quic_cv_message(dst, server) -> next
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | the message |
| `server` | input | u64: 1 when we are the server |

### Function does

- Signs with ECDSA P-256 the SHA-256 of 64 spaces, the context string of our side, a zero byte and the transcript hash.
- Writes the signature in DER, and returns `dst` after the message.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 352 bytes on x86-64 (return address included), 352 bytes on ARM64, 368 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_cv_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2; the state in x27, r15, s9.
- Argument order: `dst`, `server`.

## Function `quic_cv_put`

Builds the content a CertificateVerify signs (RFC 8446 section 4.4.3).

### Signature

```
quic_cv_put(server, hash, list) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `server` | input | Little-endian u64, zero for client and nonzero for server |
| `hash` | input | 32-byte transcript digest in wire order |
| `list` | output | [`ByteList`](node.md#type-bytelist) |

### Returns

- `0` when the ByteList is complete.
- `BUFFER_TOO_SMALL` (`1`) when the initialized size is below 154 bytes.

### Caller must

- Pass 8-byte aligned pointers to the role, digest and output buffers.
- Provide 8 readable role bytes and 32 readable digest bytes.
- Establish an accessible output extent independently of its size header and initialize that header to a capacity between 8 bytes and the accessible extent.
- Keep the full accessible output extent disjoint from the inputs, code and stack.
- Grant exclusive access to the writable output during the call.

### Function does

- On success, writes ByteList part offset 24 and live byte count 130.
- Writes 64 spaces, the 33-byte TLS 1.3 context string selected by the role, one zero separator byte and the 32-byte transcript digest.
- Preserves the caller-initialized size header and all bytes beyond the signed content.
- Leaves the entire output untouched on insufficient capacity.
- Uses buffer addresses, capacity and role as public controls. The live result discloses the supplied digest to the caller.

### Function never

- Reads the previous contents of the output beyond its size header.
- Makes an OS call.

### Limits

- Sufficient capacity is 154 bytes.
- The x86-64 return address occupies 8 stack bytes. ARM64 and RISC-V use no stack bytes.

### ABI

- Role: L0.
- Symbol: `quic_cv_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `server`, `hash`, `list`.

### Reference

- [CertificateVerify input and ByteList construction](../../lean/Reference/QuicCvPut.lean).
- [ETHLIB transcript input at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Transcript.lean).

### Proofs

- `equal` establishes the full ByteList result, rollback on shortage, return and frame, and a digest-independent instruction and memory trace. The caller keeps preparation, timing and use of the result independent of private data.
- [x86-64 statements](../../lean/Expected/QuicCvPutX86_64.lean), [ARM64 statements](../../lean/Expected/QuicCvPutARM64.lean) and [RV64 statement](../../lean/Expected/QuicCvPutRISCV64.lean) instantiate the [shared requirements](../../lean/Expected/QuicCvPutBaseline.lean).
- [Verification details](../formal/quic-cv-put.md).

## Function `quic_fin_message`

Writes a Finished message.

### Signature

```
quic_fin_message(dst, secret) -> next
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | 36 bytes |
| `secret` | input | 32 bytes |

### Caller must

- Provide a readable 32-byte handshake traffic secret and an aligned TLS block with a valid transcript of at most 7,440 bytes.
- Reserve 36 writable bytes at `dst`, separate from the secret, TLS block, code and private stack. Keep the cursor one byte past the output representable.
- On ARM64 and RISC-V align `dst + 4` to eight bytes. Meet the [platform conditions](../formal/quic-fin-message.md).
- Treat addresses and transcript length as public. Keep the input bytes, outputs and stack private.

### Function does

- Writes `14 00 00 20` in hexadecimal followed by the 32-byte [Finished MAC](#function-quic_finished_mac).
- Writes the 32-byte transcript digest at TLS offset 616 and returns `dst + 36`.

### Function never

- Writes outside those outputs and its private stack.
- Makes an OS call, invokes a callback or leaves pending work.

### Limits

- The wrapper uses 96 stack bytes on x86-64 including the return address, 96 on ARM64 and 112 on RISC-V.
- Including callees the bounds are 1,920 bytes on x86-64, 1,888 on ARM64 and 2,032 on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicFinMessage.lean) constructs the complete message and digest from the initial inputs.

### Proofs

- The [`equal` proof](../formal/quic-fin-message.md) covers the linked MAC, cursor, restored ABI and traces. The expected statements cover [x86-64](../../lean/Expected/QuicFinMessageX86_64Registered.lean), [ARM64](../../lean/Expected/QuicFinMessageARM64Registered.lean) and [RISC-V](../../lean/Expected/QuicFinMessageRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_fin_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `dst`, `secret`.
- Returns the cursor in x0, rax or a0 and restores the saved registers and stack pointer.

## Function `quic_tp_int`

Writes one integer transport parameter.

### Signature

```
quic_tp_int(id, value, available, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `id` | input | aligned little-endian u64 |
| `value` | input | aligned little-endian u64 |
| `available` | input | aligned little-endian u64 wire-capacity limit |
| `out` | output | aligned 32-byte `IntegerTransportParameter` |

### Returns

- `0` when the encoded parameter fits the wire-capacity limit.
- `QUIC_BUFFER_TOO_SMALL` (`1`) when the encoded parameter exceeds the wire-capacity limit.

### Caller must

- Supply the full accessible extent of each argument with 8-byte alignment and without address wraparound.
- Keep the complete output range disjoint from the inputs, code, constants and callee stack.
- Supply an ID and value below 2^62.
- Treat the numeric address and capacity arguments, both varint widths and the return continuation as public. The widths disclose the RFC 9000 §16 ranges. The output discloses the encoded ID and value to its authorized reader.
- Apply that disclosure policy when preparing the inputs, invoking the function and consuming the output. Transmit only the reported wire prefix.
- Establish the core stack and return-address ABI and the profile's immutable executable mapping. Supply DF clear on x86-64, stack alignment at entry and valid stack headroom on every profile.

### Function does

- Writes the minimum-width encoded ID, the minimum-width encoded value width, and the minimum-width encoded value consecutively. RFC 9000 §16 and §18 define the wire format.
- Writes the number of wire bytes as a little-endian u64. It preserves bytes after the wire prefix.
- Preserves the entire output on `QUIC_BUFFER_TOO_SMALL`.
- Uses public widths, capacity and addresses to select branches, calls, copy lengths and memory access addresses. This describes architectural observations under a public instruction-cost model.

### Function never

- Reads any pre-call output byte.
- Updates portable state, retains borrowed pointers or makes OS calls.

### Limits

- A wire-capacity limit of 17 bytes suffices. The result record always occupies 32 accessible bytes.
- Stack use including nested calls is 168 bytes on x86-64 including the incoming return slot, 176 bytes on ARM64 and 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol is `quic_tp_int`, local to its object.
- Convention is the core ABI for each ISA.
- Argument order is `id`, `value`, `available`, `out`.

### Reference

- [`Quic.TPInt.result`](../../lean/Reference/QuicTPInt.lean) composes the shortest encodings from pinned [ETHLIB Varint](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Varint.lean) and applies the logical capacity check.
- The [direct-edge statement](../../lean/Expected/QuicTPIntLinked.lean) records six incoming calls and four nested calls for each linked profile.

### Proofs

- [`equal`](../formal/quic-tp-int.md) covers the status, encoded prefix and unchanged suffix, capacity failure, nested calls, ABI, memory frame, bounds and public control and address traces. Expected statements for [ARM64](../../lean/Expected/QuicTPIntARM64Baseline.lean) and [x86-64](../../lean/Expected/QuicTPIntX86_64Baseline.lean) cover Linux, macOS and Windows. The [RV64 statement](../../lean/Expected/QuicTPIntRISCV64Baseline.lean) covers Linux.

### Test vectors

- The [vector generator](../../tests/generator/tp_int.py) derives expected bytes from RFC 9000 §16 and §18, crossing the ID and value boundaries at 64, 16384, 2^30 and 2^62.
- The [Linux scoped runner](../../tests/runner/tp-int-linux.sh) exercises 20 capacities for each of 144 ID and value pairs, checking status, both guard words, preservation of input scalars and the untouched output suffix.

## Type `IntegerTransportParameter`

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | length | u64 | Number of initialized wire bytes |
| 8 | wire | 24 bytes | First `length` bytes hold the encoded parameter |

### Rules

- The record has 8-byte alignment and occupies 32 bytes.
- A successful result has a length between 3 and 17. Only the first `length` wire bytes belong to the encoded parameter.

## Function `quic_tp_write`

Encodes the transport parameters for the TLS extension under RFC 9000 section 18.

### Signature

```
quic_tp_write(config, connection, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `config` | input | 192-byte Config |
| `connection` | input | 264-byte connection prefix through the original destination ID |
| `out` | output | 96-byte record containing a little-endian u64 length followed by 88 bytes of wire capacity |

### Returns

- Zero on every permitted call. The length excludes its own eight bytes.

### Caller must

- Supply 8-byte-aligned buffers of the stated extents without address wraparound. Keep the entire output disjoint from all inputs, code and the stack.
- Supply the idle timeout, connection limit, bidirectional stream limit and stream count at Config offsets 80, 104, 112 and 120 as u64 values below 2^62.
- Supply the u64 role at offset 16 (zero for client or one for server) and the eight-byte local ID at offset 96. For a server, supply the u64 original ID length at offset 232 and up to 20 ID bytes at offset 240.
- Treat the buffer and code addresses, role, four selected configuration values and IDs sent on the wire as public. Control the preparation, invocation timing and disclosure of the extension.

### Function does

- Writes max_idle_timeout, max_udp_payload_size of 1452, initial_max_data, both initial bidirectional stream data limits and initial_max_streams_bidi. Uses the shortest encoding of each integer.
- Appends disable_active_migration and initial_source_connection_id. A server also appends original_destination_connection_id.
- Stores the length and preserves every byte after the encoded prefix. Control flow and memory addresses are independent of unused inputs and initial output contents.

### Function never

- Makes an OS call or retains a buffer pointer.

### Limits

- Encodes at most 66 wire bytes for a client and 88 for a server.
- Uses 144 stack bytes on x86-64 including its return address, 160 on ARM64 and 176 on RISC-V. Reserve the additional [integer writer](#function-quic_tp_int) stack for six consecutive calls.

### ABI

- Role: L0.
- Symbol: `quic_tp_write`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `config`, `connection`, `out`.

### Reference

The [reference](../../lean/Reference/QuicTPWrite.lean) uses ETHLIB varints and
the [integer parameter encoder](../../lean/Reference/QuicTPInt.lean).
The [capacity proof](../../lean/Proofs/QuicTPWriteBounds.lean) covers
both roles. The [vectors](../../tests/verification/quic_tp_write_vectors.c)
check 440 cases, including every permitted original ID length and the largest
62-bit values. The [Lean vector generator](../../tests/verification/QuicTPWriteReferenceVectors.lean)
supplies all 96 expected output bytes for each case.

### Proofs

- `equal` covers the six integer calls, both role paths, the full record, register restoration and equal public traces. See the [contract](../../lean/Expected/QuicTPWriteMachine.lean) and [assumptions](../formal/quic-tp-write.md).
- [x86-64 statements](../../lean/Expected/QuicTPWriteX86Machine.lean) cover Linux, macOS and Windows.
- [ARM64 statements](../../lean/Expected/QuicTPWriteARM64Machine.lean) cover Linux, macOS and Windows.
- [RISC-V statement](../../lean/Expected/QuicTPWriteRISCV64Machine.lean) covers Linux.

## Function `quic_cid_is`

Compares bytes with a connection ID.

### Signature

```
quic_cid_is(p, n, cid, equal) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | Byte span |
| `n` | input | Little-endian u64 byte count |
| `cid` | input | 32-byte [`ConnectionId`](packet-protection.md#type-connectionid) |
| `equal` | output | Little-endian u64 comparison outcome |

### Returns

- `0` for every call.

### Caller must

- Provide a readable, 8-byte-aligned length word and a readable, 8-byte-aligned connection ID record.
- Pass an 8-byte-aligned base at `p` and provide `n` readable bytes there when both lengths agree and are at most 20. An empty span needs no readable byte at `p`.
- Keep the 8-byte-aligned writable output separate from the inputs, code and callee stack.
- Keep borrowed memory and linked code stable throughout the call.
- Treat the input addresses and lengths as public and use the result in accordance with the caller's disclosure policy.

### Function does

- Writes `1` when the lengths agree, are at most 20 and all compared bytes match.
- Writes `0` for unequal lengths, either length above 20 or a byte mismatch.
- Reads all bytes in the compared spans when their lengths agree and are within bounds.
- Preserves the input buffers and core ABI nonvolatile state.

### Function never

- Reads either payload when the lengths are unequal or either length exceeds 20.
- Reads the record's padding.
- Makes an OS call.

### Limits

- Stack of its own and the tail callee combined: 8 bytes on x86-64 (return address included), 0 bytes on ARM64 and RISC-V.
- Compares at most 20 bytes from each input.

### ABI

- Role: L0.
- Symbol: `quic_cid_is`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `p`, `n`, `cid`, `equal`.
- Tail call: `quic_equal` on equal lengths within bounds.

### Reference

- [`Quic.CidIs.reference`](../../lean/Reference/QuicCidIs.lean), using ETHLIB's byte-span equality and the pinned connection ID wire limit.

### Proofs

- `equal` applies the shared baseline to the seven [registered target statements](../formal/quic-cid-is.md).

## Function `quic_tp_read`

Reads the transport parameters of the peer.

### Signature

```
quic_tp_read(p, end) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the parameters |
| `end` | input | their end |

### Caller must

- Provide a readable extension from `p` to `end` excluding `end`, with `p ≤ end` and no address wrap. The bytes may be malformed.
- Supply an aligned connection with at least 2,120 accessible bytes, the local role, Retry flag and the expected connection IDs. Grant exclusive access to the connection and stack and keep them separate from each other, the input and the executable code.
- Treat the layout, parameter IDs and lengths, both header encoding widths, integer parameter encodings, local role, Retry state, connection ID lengths and comparison results, and prior send limit as public. Protect the reset token and keep its contents private. The caller controls timing and the use of the result.

### Function does

- Ignores unknown parameters. Rejects duplicate known parameters and checks the required connection IDs and integer limits. A server's preferred address is skipped without interpreting its contents.
- On success, installs the peer limits and any received reset token. Raises the send limit if the peer grants more credit. Returns zero.
- On a transport parameter error, returns `TRANSPORT_PARAMETER_ERROR` (8) and leaves the connection unchanged.

### Function never

- Makes an OS call, retains the input, or publishes partial results on an error.

### Limits

- Uses 256 stack bytes on x86-64 including the incoming return address, 256 on ARM64 and 272 on RISC-V, plus the stack of the active callee.
- Each complete parameter consumes at least two bytes, including parameters with empty values.

### Reference

The [reader](../../lean/Reference/QuicTPRead.lean) uses the ETHLIB variable-length
integer decoder. The [reference proofs](../../lean/Proofs/QuicTPRead.lean)
cover the iteration bound, rollback and send limit. The
[tests](../../tests/verification/QuicTPReadReferenceVectors.lean) cover
both roles, Retry, truncated fields and errors after valid fields.

### ABI

- Role: L0.
- Symbol: `quic_tp_read`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1.
- Argument order: `p`, `end`.

### Proofs

- The [seven target statements](../formal/quic-tp-read.md#whole-function-equivalence) establish `equal` for accepted and rejected inputs, including exact bytes, rollback and two-run traces.

## Function `quic_client_hello`

Sends our ClientHello.

### Signature

```
quic_client_hello() -> error
```

### Function does

- Offers TLS_AES_128_GCM_SHA256 and TLS 1.3.
- Offers the groups x25519 and secp256r1, and a key share of the chosen group.
- Offers ecdsa_secp256r1_sha256 and ed25519.
- Offers the ALPN "libp2p" and our transport parameters.
- Echoes the cookie of a HelloRetryRequest.
- Sends it on the Initial CRYPTO stream.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 224 bytes on x86-64 (return address included), 224 bytes on ARM64, 240 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_client_hello`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.

## Function `quic_tls_start`

Starts the handshake of a client.

### Signature

```
quic_tls_start() -> error
```

### Function does

- Sends a ClientHello with an x25519 key share.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_tls_start`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.

## Function `quic_on_server_hello`

Takes a ServerHello or a HelloRetryRequest.

### Signature

```
quic_on_server_hello(p, end) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the message body |
| `end` | input | its end |

### Function does

- Checks the version, the cipher suite and the key share.
- For a HelloRetryRequest, sends a new ClientHello for the group it names, once.
- For a ServerHello, derives the Handshake keys.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_server_hello`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.
- Argument order: `p`, `end`.

## Function `quic_message_hash`

Replaces ClientHello1 in the transcript with its message_hash after a HelloRetryRequest (RFC 8446 section 4.4.1).

### Signature

```
quic_message_hash()
```

### Caller must

- Supply the TLS block in the saved register listed below. Establish an
  aligned allocation through byte 8167 independently of its contents. At
  byte 704 the transcript ByteList has size 7464, data offset 24 and a
  count in 0 through 7440.
- Keep the code, stack and TLS storage mapped until return. Provide exclusive
  writable storage for the stack, digest, count and first 36 payload bytes.
  Concurrent users must preserve the input and use disjoint writable storage.
- Treat code and data addresses, stack pointer, return location and input
  count as public. The payload, saved data and previous scratch contents are
  private. The caller controls invocation timing and use of the resulting hash.

### Function does

- Hashes the original transcript at byte 728 with SHA-256. Stores the digest
  at byte 616 and replaces the transcript with `fe 00 00 20` followed by that
  digest. Writes the little-endian count 36 at byte 720.
- Preserves every other TLS byte, including unused transcript room, and
  returns without a status result.

### Function never

- Makes an OS call, invokes a callback, queues work or retains a borrow.

### Limits

- The wrapper needs 112 bytes on x86-64 including the nested return word,
  112 bytes on ARM64 and 128 bytes on RISC-V. With both nested hash frames
  it needs 712, 624 and 720 bytes respectively. The x86-64 caller also
  supplies its own return word.
- The wrapper executes 64, 62 and 277 instructions respectively. The full
  call takes at most 610,000 modeled instructions at every admitted length.

### Reference

- The [Lean reference](../../lean/Reference/QuicMessageHash.lean) defines the
  synthetic message. The [`equal` proof](../formal/quic-message-hash.md)
  covers the linked helper, its nested hash and two-run traces.

### ABI

- Role: L0.
- Symbol: `quic_message_hash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.

## Function `quic_on_ee`

Takes EncryptedExtensions.

### Signature

```
quic_on_ee(p, end) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the message body |
| `end` | input | its end |

### Caller must

- Supply a readable message body from `p` to `end` excluding `end`, with `p ≤ end` and no address wrap. The body may be malformed.
- Provide the client connection and expected IDs required by [`quic_tp_read`](#function-quic_tp_read). Give the call exclusive access to the connection, stack and aligned TLS work area in step scratch. Keep these disjoint from one another, the input and code.
- Treat the extension headers, ALPN and the reader's public fields as public. Protect the reset token and private scratch space.

### Function does

- Checks the outer length, extension boundaries, singleton ALPN "libp2p" and presence of the transport parameters. Skips other extensions. Rejects a repeated ALPN or transport extension.
- Returns `0x132` for malformed framing or a duplicate recognized extension, `0x178` for an invalid or missing ALPN, and `0x16d` for missing transport parameters. An invalid ALPN is rejected before the duplicate check.
- After these checks, returns the transport reader's status and installs the reader's results on success. Every nonzero return preserves the entire connection.

### Function never

- Makes an OS call or retains an input pointer.

### Limits

- Uses 144 stack bytes on x86-64 including the incoming return address, 128 on ARM64 and 144 on RISC-V, plus the stack of the active callee.
- Stages nine bytes at `SC_TLS` to check the ALPN.

### ABI

- Role: L0.
- Symbol: `quic_on_ee`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1 and the step scratch base in x28, r14, s10.
- Argument order: `p`, `end`.

### Proofs

- The [seven target statements](../formal/quic-on-ee.md#execution-and-disclosure) establish `equal` for complete and malformed messages, including nested calls, exact connection bytes, rollback and two-run traces.

## Function `quic_alpn_libp2p`

Checks a TLS ALPN extension for the libp2p protocol identifier.

### Signature

```
quic_alpn_libp2p(p, available, found) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | ALPN extension data bytes |
| `available` | input | Accessible extent in bytes, as a little-endian u64 |
| `found` | output | Little-endian u64 decision |

### Returns

- `0` completes the call and publishes the decision for any supplied wire bytes.

### Caller must

- Loan a readable byte range of the extent independently supplied in `available`.
- Provide an eight-byte-aligned base for `p`.
- Provide aligned eight-byte buffers for `available` and `found`.
- Keep `found` disjoint from both inputs, code and the stack.
- Treat the wire bytes, accessible extent and address geometry as public.

### Function does

- Writes 1 for a completely valid ALPN list containing the protocol name `libp2p`.
- Writes 0 for a malformed list or a valid list without that name.
- Checks that the length prefix covers exactly the bytes after the prefix.
- Validates every name length, including names after a match.
- Handles lists of offers in ClientHello. The EncryptedExtensions caller also requires the extension extent to be nine bytes, which together with a successful match fixes the selected list to a singleton.
- Both callers stage the validated extension in aligned TLS scratch. ClientHello bounds this copy by the CRYPTO receive capacity.

### Function never

- Reads beyond the supplied extent.
- Modifies input bytes.
- Makes an OS call.

### Limits

- The extension extent can be at most 65535 bytes for a positive decision.
- The scan examines at most 32767 entries, including a malformed final entry.
- Stack use is eight bytes on x86-64 for the return address and zero bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- The local symbol is `quic_alpn_libp2p`.
- Uses the core ABI for each ISA in ARCHITECTURE.md section 6.
- The argument order is `p`, `available`, `found`.

### Reference

- [Local Lean adapter](../../lean/Reference/QuicAlpnLibp2p.lean) to [the pinned ETHLIB ALPN decoder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Extensions.lean).
- [The Lean agreement theorem](../../lean/Proofs/QuicAlpnLibp2pReference.lean) proves the byte-list decision against ETHLIB over all input lists.
- [Linked execution verification](../formal/quic-alpn-libp2p.md) lists the profile theorems, artifact digests, and replay commands.

### Proofs

The `equal` claim covers seven core targets. The statements for
[ARM64](../../lean/Expected/QuicAlpnLibp2pARM64Baseline.lean) and
[x86-64](../../lean/Expected/QuicAlpnLibp2pX86_64Baseline.lean) cover Linux,
macOS and Windows. The [RV64GC statement](../../lean/Expected/QuicAlpnLibp2pRISCV64Baseline.lean)
covers Linux. The caller protects the previous output contents, keeps
the input stable, controls invocation timing and treats the result as public.

### Test vectors

- [TLS reader vectors](../../tests/runner/rd8_linux.c) cover empty, truncated, singleton and multiple-name vectors, including malformed suffixes after a match.
- [TLS extent vectors](../../tests/runner/rd16_linux.c) cover every truncation of a matching singleton and check that the output's guard words are preserved.

## Function `quic_sigalgs_ok`

Checks for ecdsa_secp256r1_sha256 in a TLS signature_algorithms extension.

### Signature

```
quic_sigalgs_ok(p, available, found) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | Extension data bytes with an eight-byte-aligned base |
| `available` | input | Accessible extent in bytes, as a little-endian u64 |
| `found` | output | Little-endian u64 decision |

### Returns

- `0` completes the call and publishes the decision for any supplied wire bytes.

### Caller must

- Loan a readable byte range of the extent independently supplied in `available`.
- Align all three buffer bases to eight bytes. A zero extent permits a null wire pointer.
- Keep `found` disjoint from the wire bytes, the extent word, executable code, and return storage.
- Treat the extension, its extent and the call's address geometry as public.

### Function does

- Writes 1 for a completely valid signature-algorithm list containing `0x0403`.
- Writes 0 for a malformed list or for a valid list without `0x0403`.
- Requires an outer extent of at most 65535 bytes and an even list length of at least 2.
- Checks that the length prefix accounts for every byte after the prefix before searching.

### Function never

- Reads beyond the accessible extent.
- Modifies input bytes.
- Makes an OS call.

### Limits

- Stack use is eight bytes on x86-64 for the return address and zero bytes on ARM64 and RISC-V.
- The scan examines at most 32766 two-byte entries.

### ABI

- Role: L0.
- The local symbol is `quic_sigalgs_ok`.
- Uses the core ABI for each ISA in ARCHITECTURE.md section 6.
- The argument order is `p`, `available`, `found`.

### Reference

- [Local Lean adapter](../../lean/Reference/QuicSigalgsOk.lean) to [the pinned ETHLIB TLS extension decoder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Extensions.lean).
- [The Lean agreement theorem](../../lean/Proofs/QuicSigalgsOkReference.lean) proves the byte-list decision against ETHLIB, including malformed inputs.

### Proofs

- Proof ID `equal` registers the section 8 baseline for Linux, macOS and Windows on [ARM64](../../lean/Expected/QuicSigalgsOkARM64Baseline.lean) and [x86-64](../../lean/Expected/QuicSigalgsOkX86_64Baseline.lean), and Linux on [RV64](../../lean/Expected/QuicSigalgsOkRISCV64Baseline.lean).
- The [development evidence](../formal/quic-sigalgs-ok.md) records the fetched theorems, linked callers, runtime premises, and replay results.

### Test vectors

- [TLS reader vectors](../../tests/runner/rd16_linux.c) cover exact extent, truncated input and an odd-length list whose first entry is the selected scheme. Expected decisions follow the pinned ETHLIB decoder.

## Function `quic_on_cr`

Validates a TLS CertificateRequest body in the handshake.

### Signature

```
quic_on_cr(input, span, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | Aligned window in the CRYPTO receive allocation |
| `span` | input | Two little-endian u64 words giving first and exclusive end offsets from the window base |
| `outcome` | output | One little-endian u64 word with zero for acceptance or a QUIC CRYPTO_ERROR |

### Returns

- Returns status zero for a completed decision, including rejection.
- The dispatcher sets the certificate-request flag and advances the stage only for an accepted request.

### Caller must

- Align all three buffers to eight bytes. Supply a readable input extent through end, independently of the message contents. Keep first at most seven, first at most end, and end at most 4080.
- Keep the output and stack disjoint from each other, the input buffers and executable code. Invoke only for handshake type 13 after removing the four-byte header.

### Function does

- Checks the counted context, the extension block and every extension length against the supplied span. Malformed framing reports decode_error (0x132).
- Rejects duplicate extension types, nonempty contexts and extensions forbidden in a CertificateRequest with illegal_parameter (0x12f). Accepts unrecognized extension types subject to framing and uniqueness.
- Requires signature_algorithms (missing_extension, 0x16d). A malformed signature vector reports decode_error. A valid list without ecdsa_secp256r1_sha256 (0x0403) reports handshake_failure (0x128).
- Follows the pinned ETHLIB message decoder's error order. A malformed entry within the declared extension block precedes duplicate detection. Duplicates precede a trailing-body error.

### Function never

- Writes TLS state, stages a copy of the peer's message, retains pointers or calls the OS.

### Verification

- [Linked `equal` statements and disclosure for all seven targets](../formal/quic-on-cr.md)
- [CertificateRequest vectors](../../tests/verification/quic_on_cr_vectors.c)

### Disclosure

- The caller treats the addresses, offsets, framing, extension types, signature schemes and decision as public for the local trace. It protects preparation, invocation timing and use of the decision under the handshake disclosure policy. Context contents and opaque extension payloads need no disclosure.

### Limits

- The stack bounds are 24 bytes on x86-64 including the return address and zero bytes on ARM64 and RV64. Each duplicate scan revisits only earlier complete extension headers.

### ABI

- Role: L0.
- Symbol: `quic_on_cr`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `input`, `span`, `outcome`.

## Function `quic_on_cert`

Takes the Certificate of the peer.

### Signature

```
quic_on_cert(p, end) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the message body |
| `end` | input | its end |

### Function does

- Requires an empty context and exactly one certificate.
- Checks it with `quic_cert_check` at the Unix time of the step.
- A dialer checks the peer ID it named (`quic_peer_id_ok`).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_cert`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.
- Argument order: `p`, `end`.

## Function `quic_peer_id_ok`

Checks the peer ID the dialer named.

### Signature

```
quic_peer_id_ok() -> equal
```

### Caller must

- Supply an eight-byte aligned TLS block with 704 readable bytes, disjoint
  from the call stack. The little-endian host key length at offset 312 is
  at most 128. The expected peer ID length at offset 648 is at most 48.
  The corresponding byte strings start at offsets 320 and 656.
- Provide a valid core ABI return, an aligned writable stack, and readable
  linked code and constants disjoint from the stack. Clear DF on x86-64.

### Function does

- Form the identity multihash for a key of up to 42 bytes. For longer
  keys, prefix the SHA-256 digest with bytes `12 20` in hexadecimal.
- Return 1 for an exact match with the supplied peer ID and 0 otherwise.

### Function never

- Modify the TLS block, write outside the stack or make an OS call.
- Branch or select a memory address based on the key or peer ID bytes.
  Both lengths are public.

### Limits

- The wrapper uses 352 bytes on x86-64 including its return word, 352
  bytes on ARM64 and 368 bytes on RISC-V. Including nested calls, provide
  856 bytes below the x86-64 entry stack pointer plus its incoming return
  word, 768 bytes on ARM64 and 848 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicPeerIDOk.lean) defines
  the multihash and comparison. The [`equal` proof](../formal/quic-peer-id-ok.md)
  covers the result, linked calls, return state and paired execution traces.

### ABI

- Role: L0.
- Symbol: `quic_peer_id_ok`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.

## Function `quic_on_cv`

Takes the CertificateVerify of the peer.

### Signature

```
quic_on_cv(p, end, server) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the message body |
| `end` | input | its end |
| `server` | input | u64: 1 when the peer is the server |

### Function does

- Verifies ecdsa_secp256r1_sha256 in DER for a P-256 key, or ed25519 for an Ed25519 key, over the transcript hash.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 496 bytes on x86-64 (return address included), 480 bytes on ARM64, 496 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_on_cv`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `p`, `end`, `server`.

## Function `quic_on_fin`

Takes the Finished of the peer.

### Signature

```
quic_on_fin(p, end, secret) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the message body |
| `end` | input | its end |
| `secret` | input | 32 bytes: the handshake traffic secret of the peer |

### Caller must

- Supply a readable body from `p` to `end` with `p ≤ end` and a readable 32-byte handshake traffic secret.
- Supply an aligned TLS block with a writable digest and a valid transcript of at most 7,440 bytes.
- Meet the [platform and stack conditions](../formal/quic-on-fin.md). Addresses and lengths are public.

### Function does

- Returns 306 if the body length differs from 32. Otherwise computes the [Finished MAC](#function-quic_finished_mac) and compares all 32 bytes.
- Returns zero for a match and 307 for a mismatch. Restores the original TLS digest before reading the body.

### Function never

- Leaves changes outside its private stack, including on a TLS alert.
- Branches on the comparison result or makes an OS call.

### Limits

- The wrapper uses 176 stack bytes on x86-64 including the return address, 176 on ARM64 and 192 on RISC-V.
- Including callees the bounds are 2,000 bytes on x86-64, 1,968 on ARM64 and 2,112 on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicOnFin.lean) checks the body against the MAC of the initial inputs.

### Proofs

- The [`equal` proof](../formal/quic-on-fin.md) covers both nested calls, the returned status and restored memory. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicOnFinX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicOnFinARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicOnFinRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_on_fin`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the TLS block in x20, rbp, s2.
- Argument order: `p`, `end`, `secret`.
- Returns the status in x0, rax or a0 and restores the saved registers and stack pointer.

## Function `quic_client_finish`

Ends the handshake of a client.

### Signature

```
quic_client_finish() -> error
```

### Function does

- Derives the 1-RTT keys.
- Sends our Certificate and CertificateVerify when the server asked.
- Sends our Finished on the Handshake CRYPTO stream.
- Completes the handshake.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_client_finish`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.

## Function `quic_on_client_hello`

Takes a ClientHello.

### Signature

```
quic_on_client_hello(p, end) -> result
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | the message body |
| `end` | input | its end |

### Caller must

- Supply a nonwrapping message body of at most 4080 bytes within the state's CRYPTO receive block. Keep that block live until the server consumes the selected key share.
- Place `end` at or below `2^64 - 65536`. The handler adds 16-bit lengths to the cursor before comparing candidate ends with the enclosing limit. It needs no readable bytes beyond `end`.
- Supply the server connection and expected connection IDs required by [`quic_tp_read`](#function-quic_tp_read), the aligned TLS block and the state base. Set `T_HRR` to indicate whether the server has already requested a retry.
- Lend the aligned 4096-byte TLS work area at step scratch offset 8024. Keep this area, the stack, connection, TLS block, message and code mutually disjoint. Give the call exclusive access to mutable storage.

### Function does

- Checks the legacy version, empty session ID, cipher list, null compression and exact extension framing. Stages signature algorithms and ALPN in the TLS work area for their respective readers.
- Requires TLS 1.3, TLS_AES_128_GCM_SHA256, ecdsa_secp256r1_sha256, the ALPN "libp2p" and exactly one transport parameter extension. Checks the transport parameters after validating the other offers.
- Prefers the last 32-byte X25519 share to the last 65-byte secp256r1 share. With no usable share, requests a retry for an offered group, preferring X25519. A second retry fails.
- Returns zero on either successful outcome. Publishes transport limits and the selected group at TLS offset 8. The words at TLS offsets 632 and 640 hold the share's byte offset from the state base and its length. Both words are zero for a retry.
- On error, returns the protocol, TLS or transport error code and preserves every state byte. The private stack and TLS work area may change.

### Function never

- Makes an OS call.

### Disclosure

- The two-run claim fixes the layout, retry flag, prior transmit limit and public transport context. For a valid prefix it also fixes cipher suites, extension framing, version and group offers, signature algorithms, ALPN and key share group and length fields. Client random bytes, key contents and ignored payloads may differ. The transport reader's public relation applies to connection IDs and encoded parameters.

### Limits

- Uses 160 stack bytes on x86-64 including the return address, 160 on ARM64 and 176 on RISC-V, plus the stack of the active callee.

### ABI

- Role: L0.
- Symbol: `quic_on_client_hello`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- On ARM64, x86-64 and RISC-V respectively, the connection is in x19, rbx, s1, the TLS block in x20, rbp, s2, the state base in x27, r15, s9 and the step scratch base in x28, r14, s10.
- Argument order: `p`, `end`.

### Proofs

- The [seven target statements](../formal/quic-on-client-hello.md#execution-and-disclosure) establish `equal` for first return, status, connection and TLS bytes, rollback and paired traces including nested calls.

## Function `quic_server_hello`

Sends a ServerHello or a HelloRetryRequest.

### Signature

```
quic_server_hello(hrr) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `hrr` | input | u64: 1 for a HelloRetryRequest |

### Function does

- Sends it on the Initial CRYPTO stream.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_server_hello`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.
- Argument order: `hrr`.

## Function `quic_server_flight`

Sends the server flight.

### Signature

```
quic_server_flight() -> error
```

### Caller must

- Supply a successful ClientHello selection with a nonzero share length. Keep the share readable at its state-relative offset through key agreement.

### Function does

- Sends ServerHello and derives the Handshake keys.
- Sends EncryptedExtensions, CertificateRequest, Certificate, CertificateVerify and Finished on the Handshake CRYPTO stream.
- Derives the 1-RTT keys.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 272 bytes on x86-64 (return address included), 272 bytes on ARM64, 288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_server_flight`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- On ARM64, x86-64 and RISC-V respectively, the connection is in x19, rbx, s1, the TLS block in x20, rbp, s2, the state base in x27, r15, s9 and the step scratch base in x28, r14, s10.

## Function `quic_tls_message`

Takes one handshake message of the peer.

### Signature

```
quic_tls_message(space, type, p, end) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | input | u64: 0 Initial, 1 Handshake, 2 Application |
| `type` | input | u64: the message type |
| `p` | input | the message body |
| `end` | input | its end |

### Caller must

- Supply the complete validated message in the half-open range `[p - 4, end)` within the aligned CRYPTO receive allocation, including its four-byte handshake header.

### Function does

- Takes the message in the order of the stage, in the space the stage expects.
- After a successful ClientHello, sends a HelloRetryRequest if the selected share length is zero and starts the server flight otherwise.
- Returns CRYPTO_ERROR 0x10A (the unexpected_message alert) for any other.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_tls_message`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1; the TLS block in x20, rbp, s2.
- Argument order: `space`, `type`, `p`, `end`.

## Function `quic_append_in`

Adds a peer handshake message to the transcript.

### Signature

```
quic_append_in(transcript, source_base, input) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `transcript` | state | Aligned little-endian u64 used count followed by 7,440 bytes |
| `source_base` | input | Base of a readable CRYPTO receive window, aligned to 8 bytes |
| `input` | input extent and cursor | Aligned 16-byte descriptor with the header-inclusive little-endian byte count at byte 0 and the little-endian offset to the four-byte header at byte 8 |

### Returns

- `0` on success.
- `BUFFER_TOO_SMALL` (1) if the old count exceeds 7,440 or the message will exceed the remaining capacity.

### Caller must

- Supply the complete descriptor and establish the full readable window within the caller-owned CRYPTO receive block. The offset plus the header-inclusive count must fit the window, and the cursor calculation must have no address wrap.
- Supply the complete readable and writable transcript extent, disjoint from the window, descriptor, reachable code and return stack.
- Give the call exclusive transcript access and keep the input and executable bytes stable until return.
- Validate the message framing and handshake order. For HelloRetryRequest, validate the retry and first install the synthetic `message_hash` prefix.
- Interpret status 1 as `TLS_ERR + ALERT_INTERNAL` at the handshake dispatcher.

### Function does

- Add the four-byte header and body verbatim to the transcript before publishing the new used count.
- Preserve the complete transcript on failure.

### Function never

- Read payload bytes or write state after rejecting insufficient capacity.
- Retain buffers or invoke an operating-system operation.

### Effects

- All writes complete within the transcript borrow before return.
- The one direct tail transfer runs the linked `quic_tls_append` with the existing arguments and continuation.

### Limits

- The enclosing call uses an eight-byte return address on x86-64 and no stack on ARM64 and RV64.
- The instruction bound is 17 plus four instructions per byte on ARM64, 16 plus six per byte on x86-64, and 17 plus six per byte on RV64.

### ABI

- Role: L0.
- Symbol `quic_append_in` is local to its object.
- Argument order is `transcript`, `source_base`, `input`, using the common core ABI.

### Reference

- The [incoming append reference](../../lean/Reference/QuicAppendIn.lean) describes the header and body within the validated message span.

### Proof claims

- `equal` covers first-return execution of the wrapper and the aligned callee for all seven profiles. The [proof registration](../formal/quic-append-in.md#registered-statements) lists the expected statements and matching theorems.

## Function `quic_handshake_complete`

Marks a TLS handshake complete.

### Signature

```
quic_handshake_complete(state, connection) -> status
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
- Supply a live TLS block selected by the connection's `C_TLS` offset after peer verification.
- Meet the requirements of [space discard](connections.md#function-quic_discard_space) for the Handshake space when selected.
- Treat layout, role, selection flags and the callees' declared control decisions as public. Protect keys and payloads during preparation, invocation and use of the results.

### Function does

- Sets the TLS stage to `TS_DONE`, marks the connection active and sets `CF_COMPLETE` and `CF_TELL` to schedule CONNECTED.
- On the server, also sets `CF_CONFIRMED` and `CF_DONE_FRAME` to schedule HANDSHAKE_DONE and discards the Handshake space.
- On the client, retains the Handshake space pending confirmation.

### Function never

- Makes an OS call.
- Writes the input or retains the caller's pointer.

### Effects

- The enclosing operation controls publication of changes to the node.
- Released storage returns to the node heap. The caller must discard all outstanding references to that storage.

### Limits

- Own stack use is 64 bytes on x86-64, 112 bytes on ARM64 and 128 bytes on RISC-V. The x86-64 figure includes the return address.

### ABI

- Role: L0.
- Symbol: `quic_handshake_complete`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order is `state`, then `connection`.

### Reference

- RFC 9001 §§4.1 and 4.9.
- [Lean reference](../../lean/Reference/QuicHandshakeComplete.lean) and [formal contract](../formal/quic-handshake-complete.md).
- `equal` covers the first return and all nested calls on [ARM64](../../lean/Expected/QuicHandshakeCompleteARM64.lean) and [x86-64](../../lean/Expected/QuicHandshakeCompleteX86.lean) for Linux, Windows and macOS, and on [RV64](../../lean/Expected/QuicHandshakeCompleteRISCV64.lean) for Linux.

## Function `quic_tls_feed`

Takes the complete handshake messages of a space.

### Signature

```
quic_tls_feed(space) -> error
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `space` | input | u64: 0 Initial, 1 Handshake, 2 Application |

### Function does

- Hands each complete message at the start of the CRYPTO data to `quic_tls_message`, in order.
- Keeps the rest.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_tls_feed`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the connection in x19, rbx, s1.
- Argument order: `space`.

## Function `quic_crx_compact`

Compacts the CRYPTO receive block after TLS takes a contiguous prefix. [RFC 9000 §7.5 and §19.6](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.6) define the CRYPTO stream and its offset limit.

### Signature

```
quic_crx_compact(space, block) -> status
```

### Arguments

| Name | Role | Type and accessible extent |
|---|---|---|
| `space` | state | 496-byte packet number space as defined in `include/state.inc` |
| `block` | state | 4,080-byte CRYPTO receive payload, excluding the allocator header |

### Caller must

- Supply both complete extents independently from the argument bytes. Both bases are 8-byte aligned. Exclusively lend the disjoint regions for the call, separated from code and the stack.
- Supply the live receive block for the given space. The TLS feed reloads the heap offset after TLS returns and exits if TLS discarded the space and freed the block.
- Treat the active endpoints, base, bytes taken, count and argument addresses as public control data. Keep packet keys, payload bytes, gap bytes and inactive interval slots private.

### Function does

- Checks the active count (at most four), nonempty intervals with a strict gap between consecutive intervals, and the absolute last end (at most 2^62 − 1). A nonzero taken count must fit in the first interval, which must start at zero.
- Returns 2 for invalid metadata. Otherwise returns 1 (`BUFFER_TOO_SMALL`) when the last end exceeds the block capacity. Both failure statuses preserve both buffers byte-for-byte.
- Returns zero without writing when no bytes were taken. Otherwise moves the bytes from the taken offset up to the last active end down to the start, including any gap bytes. The copy proceeds forward and permits overlap inside the block.
- Adds the taken count to the stream base, clears the taken count and shifts the active endpoints down. When the first interval becomes empty, removes it and retains the shifted final interval in the newly inactive slot.
- Preserves payload bytes outside the moved destination and space bytes outside the metadata and originally active interval slots.

### Function never

- Reads packet keys or initially inactive interval slots.
- Calls another function or performs an external action.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address), zero on ARM64 and RISC-V.
- At most 4,079 payload bytes are moved. Every interval scan or shift is bounded by four entries.

### ABI

- Role: L0.
- Symbol: `quic_crx_compact`, local to its object.
- Convention: core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `space`, `block`. Status is an unsigned 64-bit return value.

The receive path rejects an absolute end above 2^62 − 1 before inserting the frame, admits only block-relative ends at most 4,080, and merges touching receive intervals. The TLS feed invokes compaction only after establishing that the consumed message ends inside the first zero-based interval. These invariants keep compaction's status zero after a successful TLS call on a live block.

### Proofs

The `equal` statements cover Linux, Windows and macOS on
[ARM64](../../lean/Expected/QuicCrxCompactARM64.lean) and
[x86-64](../../lean/Expected/QuicCrxCompactX86_64.lean), and Linux on
[RV64](../../lean/Expected/QuicCrxCompactRISCV64.lean).

## Function `quic_maybe_key_update`

Starts a key update (RFC 9001 section 6) when one is due.

### Signature

```
quic_maybe_key_update()
```

### Caller must

- Provide separate, eight-byte aligned connection and state regions of at least 2,520 and 216 bytes respectively. Keep both regions exclusively available for the duration of the call.
- Supply valid role and phase bits, traffic secrets, key slots and recovery state for the connection. Provide the private stack and linked code and constants required by both callees.
- Treat the addresses, role, decision fields, clock and recovery inputs as public. Keep the traffic secrets, key material and scratch results private.

### Function does

- Checks for the active connection state, handshake confirmation and the all-ones previous-key deadline. Requires the largest acknowledged packet number to be present and at least the first packet number of this phase.
- Compares the unsigned packet count with QUIC_CFG_KEY_UPDATE. A configured zero selects 1,000,000 packets.
- Returns without changing the connection if any check fails. Otherwise calls [key update](#function-quic_key_update) and [phase start](#function-quic_phase_start), in that order.
- Records the next application packet number as the new phase's first local number. Sets the previous-key deadline to the clock snapshot plus three PTO periods, capped at the last finite timestamp.

### Function never

- Writes outside the key, phase and timer fields and the private stack.
- Calls the OS, invokes callbacks or leaves pending work.

### Limits

- Stack of its own: 16 bytes on x86-64 (return address included), 96 bytes on ARM64, 112 bytes on RISC-V.
- Including callees, the stack bounds are 1,872 bytes on x86-64, 1,920 bytes on ARM64 and 2,096 bytes on RISC-V.

### Reference

- The [Lean reference](../../lean/Reference/QuicMaybeKeyUpdate.lean) defines the decision and both sets of updates.

### Proofs

- The [`equal` claim](../formal/quic-maybe-key-update.md) covers the early exits and both nested calls. The expected statements cover Linux, Windows and macOS on [x86-64](../../lean/Expected/QuicMaybeKeyUpdateX86_64Registered.lean) and [ARM64](../../lean/Expected/QuicMaybeKeyUpdateARM64Registered.lean), and Linux on [RISC-V](../../lean/Expected/QuicMaybeKeyUpdateRISCV64Registered.lean).

### ABI

- Role: L0.
- Symbol: `quic_maybe_key_update`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9; the scratch in x28, r14, s10; the connection in x19, rbx, s1.

## Function `quic_phase_start`

Records the first local packet number and previous receive-key deadline after a key update.

### Signature

```
quic_phase_start(conn, now) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `conn` | state | Address of a `Conn` record. |
| `now` | input | Address of a 64-bit monotonic timestamp in microseconds. |

### Returns

- `QUIC_OK` (0) after publishing both connection fields.

### Caller must

- Provide aligned, live, nonoverlapping connection and timestamp extents for the duration of the call.
- Provide readable connection inputs and exclusive write access to the two updated fields.
- Keep the clock snapshot and connection inputs stable for the call.
- Provide an aligned private stack disjoint from callable code, connection and timestamp.
- Call after the new traffic keys have been installed.

### Function does

- Copies the Application Data space's next packet number to the first packet number of the local phase.
- Sets the previous receive-key deadline to the snapshot plus three current Application Data PTO periods using the existing backoff count.
- Clamps the deadline to `2^64 - 2`, including when the checked PTO helper reports an unrepresentable duration.

### Function never

- Writes outside private stack storage and the first packet number and previous receive-key deadline fields.
- Makes OS calls or retains any borrowed argument.

### Effects

- The control and data-access trace depends on public addresses, timestamp and PTO inputs.
- The implementation calls the checked `quic_pto_period` once and makes no OS calls.

### Limits

- Stack, including the deepest return-address slot where applicable, is at most 56 bytes on x86-64 and 48 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol is `quic_phase_start`, local to its object.
- Uses the core ABI for each ISA.
- Argument order is `conn`, then `now`.

### Reference

- [Local reference](../../lean/Reference/QuicPhaseStart.lean) for the internal layout and timer policy.
- [RFC 9001 §6.5](https://www.rfc-editor.org/rfc/rfc9001.html#section-6.5) covers previous receive-key retention.
- [RFC 9002 §6.2.1](https://www.rfc-editor.org/rfc/rfc9002.html#section-6.2.1) defines PTO and its backoff.
- EthLib at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` has no imported function for this recovery timer.

### Proofs

- [`equal`](../formal/quic-phase-start.md) gives the seven linked development baselines.

## Test vectors

- Scenarios
  - File: [tests/runner/runner.c](../../tests/runner/runner.c): handshake, key_update, key_update_loss, peer_id and secp256k1.
- transport-interop of libp2p/test-plans
  - File: [tests/interop/](../../tests/interop/).

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_rd8`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_rd16`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_rd24`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_tls_append`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_tls_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_hkdf_extract`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_derive_secret`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_finished_mac`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_handshake_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_app_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_install_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_next_rx_keys`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_key_update`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_crypto_out`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_key_share`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_shared`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_cert_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cv_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_cv_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_fin_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_tp_int`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_tp_write`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_cid_is`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_tp_read`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_client_hello`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_tls_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_server_hello`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_message_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_ee`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_alpn_libp2p`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_sigalgs_ok`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_on_cr`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_cert`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_peer_id_ok`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_cv`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_fin`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_client_finish`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_on_client_hello`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_server_hello`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_server_flight`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_tls_message`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_append_in`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_handshake_complete`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_tls_feed`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_crx_compact`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_maybe_key_update`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_phase_start`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |
