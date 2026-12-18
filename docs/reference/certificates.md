# Certificates

The libp2p TLS certificate and DER.

## Contents

### Functions

- [`quic_cert_verify`](#function-quic_cert_verify): checks a peer certificate.
- [`quic_cert_check`](#function-quic_cert_check): runs the libp2p TLS certificate checks with the local critical extension policy.
- [`quic_der_next`](#function-quic_der_next): reads one DER element.
- [`quic_der_take`](#function-quic_der_take): reads one DER element of a given tag.
- [`quic_bytes_is`](#function-quic_bytes_is): compares two byte strings.
- [`quic_der_digits`](#function-quic_der_digits): reads ASCII digits.
- [`quic_der_time`](#function-quic_der_time): reads a certificate time.
- [`quic_der_int_get`](#function-quic_der_int_get): reads a DER INTEGER as 32 bytes.
- [`quic_der_sig_get`](#function-quic_der_sig_get): reads a DER ECDSA signature.
- [`quic_der_int_put`](#function-quic_der_int_put): writes a DER INTEGER.
- [`quic_der_sig_put`](#function-quic_der_sig_put): writes a DER ECDSA signature.
- [`quic_low_s`](#function-quic_low_s): normalises a secp256k1 signature.
- [`quic_cert_alg`](#function-quic_cert_alg): classifies a certificate signature AlgorithmIdentifier.
- [`quic_cert_spki`](#function-quic_cert_spki): reads the SubjectPublicKeyInfo of a certificate.
- [`quic_cert_exts`](#function-quic_cert_exts): reads the extensions of a certificate.
- [`quic_ext_understood`](#function-quic_ext_understood): tells whether a critical extension may be present.
- [`quic_pb_key`](#function-quic_pb_key): reads a PublicKey protobuf.
- [`quic_cert_selfsig`](#function-quic_cert_selfsig): checks the signature of a certificate with its own key.
- [`quic_host_verify`](#function-quic_host_verify): checks the host key signature of the libp2p extension.
- [`quic_der_wrap`](#function-quic_der_wrap): writes one DER element.
- [`quic_cert_build`](#function-quic_cert_build): builds our certificate.

### Types

- [`CertInfo`](#type-certinfo): what a checked certificate holds.
- [`DerExtent`](#type-derextent): locates a DER cursor inside an aligned input buffer.
- [`DerTlv`](#type-dertlv): outputs the tag and content extents.

### Constants

- `QUIC_CERT_SCRATCH`: bytes of the scratch of `quic_cert_verify`: 2632.
- `QUIC_CERT_MAX`: the longest certificate a peer may send: 2048 bytes.
- `QUIC_CERT_P256`: kind 1: a P-256 key, ecdsa_secp256r1_sha256.
- `QUIC_CERT_ED25519`: kind 2: an Ed25519 key, ed25519.
- `QUIC_KEY_ED25519`: host key type 1.
- `QUIC_KEY_SECP256K1`: host key type 2.
- `QUIC_KEY_ECDSA`: host key type 3, checked only.

## Spec

- Document: [tls/tls.md](https://github.com/libp2p/specs/blob/c750236de43cd8b246a824b377dfdb26bae686db/tls/tls.md), libp2p/specs at commit c750236.
- Section: the certificate and its libp2p extension; DER as in RFC 5280.

## Function `quic_cert_verify`

Checks a peer certificate against the libp2p TLS spec at a Unix time.

### Signature

```
quic_cert_verify(cert, now, scratch, info) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cert` | input | [`ByteList`](node.md#type-bytelist): the DER certificate |
| `now` | input | u64: Unix time in seconds |
| `scratch` | scratch | u64 size, then the work area |
| `info` | output | [`CertInfo`](#type-certinfo) |

### Returns

- `QUIC_OK`: The certificate meets the spec; `info` holds its key and host key.
- `QUIC_BUFFER_TOO_SMALL`: The scratch is below `QUIC_CERT_SCRATCH` bytes, or `info` below 224 bytes.
- `QUIC_INVALID_CERT`: A check of `quic_cert_check` fails.

### Function never

- Writes outside the scratch, `info` and its own stack.
- Makes an OS call.

### Limits

- Stack: 2288 bytes on x86-64 (return address included), 2464 bytes on ARM64, 2496 bytes on RISC-V, callees included, the most the test runner measured.

### ABI

- Role: L2.
- Symbol: `quic_cert_verify` (`_quic_cert_verify` on macOS).
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `cert`, `now`, `scratch`, `info`.

## Function `quic_cert_check`

Runs the checks of the libp2p TLS spec on a certificate.

### Signature

```
quic_cert_check(cert, len, now, info, work) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cert` | input | `len` bytes of DER |
| `len` | input | u64 |
| `now` | input | u64: Unix time in seconds |
| `info` | output | [`CertInfo`](#type-certinfo) |
| `work` | scratch | 2624 bytes at a multiple of 8 |

### Returns

- `QUIC_OK`: Every check passes; `info` is filled.
- `QUIC_INVALID_CERT`: A check fails.

### Caller must

- Provide a readable enclosing buffer from the eight-byte-aligned address at or below `cert` up to `cert + len`, exclusive. The verification entry supplies an aligned byte-list part. The TLS Certificate message supplies seven bytes before `cert`.
- Keep the writable work and result extents disjoint from that buffer.

### Function does

- Checks for one Certificate with nothing after it.
- Checks that `now` lies inside the validity period.
- Checks for a P-256 or Ed25519 key that verifies the signature of the certificate.
- Checks that no unique ID is present.
- Checks for exactly one libp2p extension. Other critical extensions must be among the six OIDs allowed by [the local extension policy](#function-quic_ext_understood).
- Checks the host key signature of the extension (`quic_host_verify`).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_cert_check`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `cert`, `len`, `now`, `info`, `work`.

## Function `quic_der_next`

Reads one canonical DER header with content of at most 65,535 bytes.

### Signature

```
quic_der_next(base, extent, tlv) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | aligned backing buffer containing DER bytes |
| `extent` | input | [DerExtent](#type-derextent) |
| `tlv` | output | [DerTlv](#type-dertlv) |

### Returns

- `QUIC_OK` when the complete element fits.
- `QUIC_INVALID_ARGUMENT` for malformed or truncated DER and for content exceeding 65,535 bytes.

### Caller must

- Provide a readable, eight-byte-aligned backing buffer with an independently established accessible extent. The DER cursor is `base + extent.offset` and may have any byte alignment.
- Ensure that computing the cursor and the complete DER span stays within the backing buffer without address overflow.
- Provide a readable 16-byte extent and a writable 24-byte output, both eight-byte aligned. Keep the output disjoint from the complete backing buffer, extent, code, return continuation and callee stack.

### Function does

- Rejects tag byte zero and high-number tags.
- Requires a definite length in its shortest encoding. A one-octet long-form length must be at least 128. A two-octet long-form length must start with a nonzero octet.
- Reads at most four DER bytes and checks that the content fits within the accessible extent. Trailing bytes may follow the element.
- Writes the tag and offsets relative to the DER cursor on success. Leaves all output bytes unchanged on rejection.

### Function never

- Reads DER content bytes or the backing bytes before the DER cursor.
- Calls another function or makes an OS call.

### Limits

- The x86-64 return address uses eight stack bytes. ARM64 and RV64GC use zero stack bytes.
- Retires at most 44 instructions per call.

### ABI

- Role: L0. The symbol `quic_der_next` is local to the core object.
- Uses the core ABI for each ISA and passes arguments in the order shown.

### Reference

- The [Lean reference](../../lean/Reference/QuicDerNext.lean) uses [ETHLIB `headerAt`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean). The adapter adds the QUIC content limit and maps ETHLIB errors into the ABI status.
- The [formal proof and executable evidence](../formal/quic-der-next.md) record the verified contracts and how to replay them.

### Proofs

- `equal` covers fetched execution, memory and ABI safety, public traces and equality to the reference. [Expected statements](../formal/quic-der-next.md#equal)

### Test vectors

- [DER header vectors](../../tests/runner/der-next/vectors.c) derive expected results from the pinned reader and the QUIC content limit.

## Type `DerExtent`

Two little-endian u64 fields in a 16-byte input aligned to eight bytes.

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `count` | u64 | Accessible byte count from the DER cursor |
| 8 | `offset` | u64 | Byte offset from the aligned backing buffer base to the DER cursor |

## Type `DerTlv`

Three little-endian u64 fields in a 24-byte output aligned to eight bytes.

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `tag` | u64 | Tag octet extended with zeros |
| 8 | `start` | u64 | Offset of the first content byte from the DER cursor |
| 16 | `stop` | u64 | Exclusive end offset of the content from the DER cursor |

## Function `quic_der_take`

Reads one DER element of a given tag.

### Signature

```
quic_der_take(base, tag, extent, tlv) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | Aligned backing buffer for the DER span |
| `tag` | input | little-endian u64 expected tag |
| `extent` | input | Two little-endian u64 words for readable byte count from the cursor and cursor byte offset from `base` |
| `tlv` | output | [`DerTlv`](#type-dertlv) |

### Returns

- `QUIC_OK` (0) when the span begins with a canonical DER element of the requested tag.
- `QUIC_INVALID_ARGUMENT` (2) for a mismatched tag, a malformed header or an element that exceeds the input span or content limit.

### Caller must

- Supply an independently known readable backing buffer at `base` and align all four argument buffers to eight bytes.
- Ensure the cursor address and the complete span described by `extent` fit in the backing buffer without address wraparound.
- Supply an aligned writable 24-byte record disjoint from inputs, code, constants and the callee stack.

### Function does

- Parses one header and limits its content to 65,535 bytes.
- On success, writes the tag and two offsets from the DER cursor. The stop offset excludes any trailing bytes.

### Function never

- Writes the result on rejection.
- Reads beyond the supplied extent or retains a borrowed pointer.

### Limits

- Leaf with zero bytes of local stack. The x86-64 return address occupies eight bytes.
- Retires at most 49 instructions on x86-64, 47 on ARM64, and 46 on RV64GC.

### ABI

- Role: L0. Local to its object.
- Uses the core ABI.
- Argument order is `base`, `tag`, `extent`, `tlv`.
- Certificate code that uses absolute positions builds portable arguments in its stack frame and resolves offsets against the DER cursor after a successful call.

### Reference

- The [Lean reference](../../lean/Reference/QuicDerTake.lean) uses [ETHLIB `headerAt`](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean) and adds the expected-tag comparison and content limit.

### Proof claims

- `equal` for Linux, Windows and macOS on ARM64. [Expected statements](../../lean/Expected/QuicDerTakeARM64Aligned.lean)
- `equal` for Linux, Windows and macOS on x86-64. [Expected statements](../../lean/Expected/QuicDerTakeX86_64Aligned.lean)
- `equal` for Linux on RV64GC. [Expected statement](../../lean/Expected/QuicDerTakeRISCV64Aligned.lean)

[Verification scope and artifact checks](../formal/quic-der-take.md)

## Function `quic_bytes_is`

Compares two byte strings.

### Signature

```
quic_bytes_is(p, n, q, m, equal) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | `n` bytes |
| `n` | input | little-endian u64 |
| `q` | input | `m` bytes |
| `m` | input | little-endian u64 |
| `equal` | output | little-endian u64 |

### Returns

- Status 0 for every permitted call.

### Caller must

- Supply readable length words and independently establish the readable extents of both spans. The spans may overlap and their bases may be unaligned.
- Align the two length words and the exclusive writable result word to eight bytes. Keep the result separate from the inputs, code, return continuation and callee stack.
- Treat the lengths, argument addresses, code location, stack and return continuation as public. Prepare and invoke the call in accordance with the caller's disclosure policy for the compared bytes.

### Function does

- Writes 1 when both lengths and each pair of bytes are equal. Writes 0 otherwise.
- Reads both spans in full when their lengths match and reads no span bytes when their lengths differ. Two empty spans compare equal.
- Discloses the equality result. The retired instruction and data access trace depends on public inputs.

### Function never

- Makes an OS call.

### Limits

- Stack, including the return address on x86-64, is eight bytes on x86-64 and zero bytes on ARM64 and RV64GC.
- Equal lengths retire at most `10*n + 21` instructions on x86-64, `7*n + 20` on ARM64 and `9*n + 18` on RV64GC. Unequal lengths retire at most seven instructions.

### ABI

- Role: L0. The symbol `quic_bytes_is` is local to the core object.
- Uses the core ABI for each ISA and passes arguments in the order shown.
- Equal lengths tail-call [`quic_equal`](node.md#function-quic_equal) with the same return continuation.

### Reference

- The [Lean reference](../../lean/Reference/QuicBytesIs.lean) compares lengths and uses the fixed-count equality reference with ETHLIB `Base.Bytes` from revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

### Proof claims

- `equal` uses the [registered expected statements](../formal/quic-bytes-is.md)
  for the seven linked development profiles.

## Function `quic_der_digits`

Reads ASCII digits.

### Signature

```
quic_der_digits(p, n, number) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | `n` raw bytes |
| `n` | input | little-endian u64 accessible byte count |
| `number` | output | little-endian u64 outcome |

### Returns

- Status 0 for every permitted call.

### Caller must

- Establish the readable extent of `p` independently of the length word. Set the length to the number of bytes to parse within that extent.
- Align the span base, length word and result word to eight bytes. Keep the writable result word separate from inputs, code, the return continuation and callee stack.

### Function does

- Writes the base-10 value modulo 2⁶⁴ when all bytes are ASCII digits. An empty span produces zero.
- On the first byte outside ASCII 0 to 9, stops reading the span and writes the all-ones word.
- Reads the length word once and writes the result word once.

### Function never

- Makes an OS call or retains any argument pointer.

### Limits

- Stack, including the return address on x86-64, is eight bytes on x86-64 and zero bytes on ARM64 and RV64GC.
- Retires at most `11*n + 7` instructions on x86-64, `9*n + 6` on ARM64 and `9*n + 8` on RV64GC.

### ABI

- Role: L0. The symbol `quic_der_digits` is local to the core object.
- Uses the core ABI for each ISA and passes arguments in the order shown.

### Reference

- The [Lean reference](../../lean/Reference/QuicDerDigits.lean) encodes the value from [ETHLIB decimal](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Libp2p/Tls.lean#L131-L137).

### Proof claims

- `equal` for Linux, Windows and macOS on ARM64. [Expected statements](../../lean/Expected/QuicDerDigitsARM64Baseline.lean)
- `equal` for Linux, Windows and macOS on x86-64. [Expected statements](../../lean/Expected/QuicDerDigitsX86_64Baseline.lean)
- `equal` for Linux on RV64GC. [Expected statement](../../lean/Expected/QuicDerDigitsRISCV64Baseline.lean)

[Linked build and proof evidence](../formal/quic-der-digits.md)

## Function `quic_der_time`

Reads a UTCTime or GeneralizedTime as signed Unix seconds (RFC 5280 section 4.1.2.5).

### Signature

```
quic_der_time(base, tlv, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | Input | Aligned byte window that contains the DER content |
| `tlv` | Input | Three little-endian u64 words holding the one-byte tag, content start offset and exclusive stop offset relative to `base` |
| `outcome` | Output | Two little-endian 64-bit words holding validity and signed seconds |

### Returns

- Status 0 for every permitted call. A malformed time produces two zero words.
  A valid time produces validity 1 and the two's-complement timestamp,
  including −1 for the last second of 1969.

### Caller must

- Align all three buffers to eight bytes. Establish the accessible window
  independently, with start ≤ stop ≤ window size and no address wrap.
  Keep the output separate from the inputs, code and stack.
- Supply the tag in the range 0 to 255. The certificate checker adjusts
  the decoded offsets for the cursor displacement within the aligned window.
- Treat the tag, offsets, certificate time bytes and buffer locations as public.

### Function does

- Check the tag, length and final Z. Read UTCTime as YYMMDDHHMMSSZ
  with years 1950 to 2049 and GeneralizedTime as YYYYMMDDHHMMSSZ.
- Parse six decimal fields with [the digit parser](#function-quic_der_digits).
  Reject year zero, invalid calendar dates, hours above 23 and minutes or
  seconds above 59, following the [pinned ETHLIB reference](../../lean/Reference/QuicDerTime.lean).
- Write the two outcome words on every return.

### Function never

- Retains an argument pointer, changes either input or makes an OS call.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-der-time.md)

### Limits

- The handler uses 128 bytes on x86-64 including the return address, 160
  bytes on ARM64 and 176 bytes on RV64GC. The maximum including the
  decimal parser is 136, 160 and 176 bytes respectively.
- The content cursor may have any byte alignment. Each decimal field
  occupies two or four bytes in a separate aligned staging buffer.

### ABI

- Role: L0.
- Symbol: `quic_der_time`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `base`, `tlv`, `outcome`.

## Function `quic_der_int_get`

Reads the canonical DER encoding of a positive 256-bit integer.

### Signature

```
quic_der_int_get(input, bounds, next, magnitude) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | DER octets |
| `bounds` | input | Four little-endian u64 words containing input count, start offset, next capacity, and magnitude capacity |
| `next` | output | Little-endian u64 end offset or zero on rejection |
| `magnitude` | output | 32 big-endian bytes on acceptance |

### Returns

- `QUIC_OK`: Publishes the end offset and magnitude on acceptance, or the zero end offset on rejection.
- `QUIC_BUFFER_TOO_SMALL`: The next capacity is below 8 or the magnitude capacity is below 32.

### Caller must

- Provide the 32-byte bounds record and readable input for the declared count.
- Provide writable regions for the declared output capacities.
- Align each buffer base to 8 bytes. Use the start offset for an INTEGER at an unaligned position.
- Keep both outputs disjoint from each other, the input, the bounds record, executable code and the callee's return frame.
- Keep the input and bounds stable during the call.

### Function does

- Checks both output capacities before examining the input position or content.
- Accepts tag 2 with a short-form length between 1 and 33 and complete content at the supplied offset.
- Accepts positive values from 1 through 2^256 − 1. Rejects zero.
- Requires a leading zero exactly when the first magnitude octet has its high bit set. Rejects redundant sign octets, negative encodings and values above 256 bits.
- Allows trailing input and reports the offset immediately after the INTEGER, relative to the original input base.
- Publishes a zero next offset when the offset is outside the input or the encoding is rejected.
- Treats the peer DER and bounds as public data, including lengths, tag and sign information.

### Function never

- Reads past the declared input count.
- Writes the magnitude on protocol rejection or either output on sizing failure.
- Reads the entry contents of either output.
- Makes an OS call or invokes a callee.

### Limits

- Stack: 8 bytes on x86-64 including the return word, zero on ARM64 and RISC-V.
- On acceptance writes one next word and exactly 32 magnitude bytes.

### ABI

- Role: L0.
- Symbol: `quic_der_int_get`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `input`, `bounds`, `next`, `magnitude`.

### Reference

- [Lean reference](../../lean/Reference/QuicDerIntGet.lean).
- [Canonical prefix requirements](../../lean/Requirements/QuicDerIntGet.lean) use [ETHLIB DER](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean), pinned at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
- Encoding follows ITU-T X.690 (02/2021) sections 8.1.3 and 8.3, as pinned by the [DER INTEGER writer](#function-quic_der_int_put).

### Formal verification

The registered `equal` statements cover [x86-64](../../lean/Expected/QuicDerIntGetX86_64Baseline.lean),
[ARM64](../../lean/Expected/QuicDerIntGetARM64Baseline.lean) and
[RV64](../../lean/Expected/QuicDerIntGetRISCV64Baseline.lean).

Fetched execution is proved against the pinned DER semantics for the linked x86-64 and ARM64 bodies on Linux, macOS and Windows, and the linked RV64 body on Linux. The `Baseline.Equal` theorems cover publication, output independence, ABI preservation, readable and writable footprints, and public traces within 256 retirements. [x86-64 proof](../../lean/Proofs/QuicDerIntGetX86_64.lean) · [ARM64 proof](../../lean/Proofs/QuicDerIntGetARM64.lean) · [RV64 proof](../../lean/Proofs/QuicDerIntGetRISCV64.lean)

The replay rebuilds the independently sealed expected modules and the full pinned ETHLIB DER and ByteOrder sources before loading candidate proofs. It checks the exact theorem statements and axiom dependencies, then replays the kernel with `leanchecker --fresh`. The linked-image audit checks each exact function image, the two incoming calls from `quic_der_sig_get`, and the absence of nested calls. The RV64 replay also checks Sail decoding for all 61 linked instructions. [Replay](../../tests/verification/replay_der_int_get_scoped.sh) · [Linked-image audit](../../tests/verification/check_der_int_get_linked.py)

The Lean vectors exercise 65,280 positive ETHLIB encodings, including truncation and independent output shortages. The isolated ELF harness exercised each of the seven exact linked bodies with 286,770 cases. [Lean vectors](../../tests/runner/lean/QuicDerIntGetVectors.lean) · [Runtime fixture](../../tests/runner/der_int_get_image_vectors.c)

[Verification evidence](../formal/quic-der-int-get.md)

## Function `quic_der_sig_get`

Reads a DER ECDSA signature.

### Signature

```
quic_der_sig_get(input, bounds, found, signature) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `input` | input | Public peer DER bytes |
| `bounds` | input | Three little-endian u64 words containing the input count, found capacity and signature capacity |
| `found` | output | Little-endian u64 word holding 1 on acceptance and 0 on protocol rejection |
| `signature` | output | Two 32-byte big-endian magnitudes in order, r and s |

### Returns

- `QUIC_OK` publishes acceptance or protocol rejection through `found`.
- `QUIC_BUFFER_TOO_SMALL` means the found capacity is below 8 bytes or the signature capacity is below 64 bytes.

### Caller must

- Provide the 24-byte bounds record and a readable input region covering the count from an independently known extent.
- Provide writable output regions covering the capacities from independently known extents.
- Align all four buffer bases to 8 bytes.
- Keep the outputs disjoint from each other, the input, the bounds record, executable code and the stack.
- Keep both inputs stable during the call.

### Function does

- Checks output capacities before examining the input length or contents.
- Accepts one complete canonical short-form SEQUENCE of exactly two positive DER INTEGERs with magnitudes at most 256 bits.
- Calls `quic_der_int_get` at offset 2 after validating the SEQUENCE header, then at the returned offset if the first INTEGER succeeded.
- Publishes each successfully parsed magnitude in its corresponding slot even if a later check rejects the signature.
- Treats the peer DER and its bounds as public data.

### Function never

- Reads beyond the declared input count or reads the outputs' entry contents.
- Changes either output on sizing failure.
- Changes a magnitude slot whose INTEGER was unparsed or rejected.
- Makes an OS call.

### Limits

- Stack including callees and return words is 88 bytes on x86-64 and 80 bytes on ARM64 and RISC-V.
- The three callers stage up to 72 bytes of potentially unaligned wire data in a separate aligned buffer.

### ABI

- Role: L0.
- Symbol `quic_der_sig_get`, local to its object.
- Core ABI for each ISA under section 6 of the architecture standard.
- Argument order `input`, `bounds`, `found`, `signature`.

### Reference

[Lean reader](../../lean/Reference/QuicDerSigGet.lean) ·
[ETHLIB DER at c8ebfed](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean)

### Proofs

- [`equal` for all seven linked targets](../formal/quic-der-sig-get.md), including both calls to `quic_der_int_get`.

## Function `quic_der_int_put`

Writes the canonical DER INTEGER for an unsigned 256-bit value.

### Signature

```
quic_der_int_put(src; dst, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `src` | input | 32 bytes, unsigned big endian |
| `dst` | output | 35 bytes |
| `written` | output | aligned little-endian u64 |

### Returns

Status 0. The length in `written` includes the tag and length octets.

### Caller must

- Provide accessible, nonwrapping extents for all three buffers throughout the call.
- Keep the writable extents pairwise disjoint and separate from the input, code, constants and callee stack.
- Use this encoding on public values. The signature callers supply the scalars to be published.

### Function does

- Writes tag 0x02, the short-form content length and the minimal nonnegative two’s-complement representation.
- Drops leading zero bytes, keeping one byte for zero, and adds a leading zero when the first retained byte has its high bit set.
- Writes the encoded length to `written` and preserves the unused destination bytes.

### Function never

- Writes the input or accesses either output's initial bytes.
- Calls another function or makes an OS call.

### Effects

The trace depends on the leading zero count and the high bit of the first retained byte. These determine the encoded length and all branch and memory access decisions. Remaining source bytes affect the published encoding without influencing the trace.

### Limits

- No stack allocation. x86-64 reads its 8-byte return slot.

### ABI

- Role: L0.
- Symbol `quic_der_int_put`, local to its object.
- Core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order `src`, `dst`, `written`.

### Reference

[Lean reference](../../lean/Reference/QuicDerIntPut.lean) using [ETHLIB DER INTEGER](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean).

### Formal verification

The registered `equal` statements cover [x86-64](../../lean/Expected/QuicDerIntPutX86_64Baseline.lean),
[ARM64](../../lean/Expected/QuicDerIntPutARM64Baseline.lean) and
[RV64](../../lean/Expected/QuicDerIntPutRISCV64Baseline.lean).

The fetched execution proofs establish `Baseline.Equal` on x86-64 and ARM64 Linux, Windows and macOS, and on RV64 Linux. The x86-64 retirement bound is 273, reached by the input with 31 zero bytes followed by 0x80. ARM64 and RV64 use a bound of 272. The RV64 linked body is 82 bytes. Its final compressed return fetch uses a full aligned word, including two bytes of linked padding. [ARM64 proof](../../lean/Proofs/QuicDerIntPutARM64.lean) · [x86-64 proof](../../lean/Proofs/QuicDerIntPutX86_64.lean) · [RV64 proof](../../lean/Proofs/QuicDerIntPutRISCV64.lean)

The independent replay builds the sealed expected modules against the pinned full ETHLIB DER implementation before loading the candidate proof. It checks each exact theorem statement and permitted axioms, replays the proof with `leanchecker --fresh`, compares exact linked bytes including the RV64 fetch padding, and verifies the two incoming calls from `quic_der_sig_put` in each linked profile. It checks 262,144 encoded values against the ETHLIB reference. The sealed runtime log separately records 262,144 cases for each exact linked body in the isolated ELF harness. [Replay](../../tests/verification/replay_der_int_put_scoped.sh) · [Linked evidence check](../../tests/verification/check_der_int_put_linked.py)

## Function `quic_der_sig_put`

Writes a DER ECDSA signature. The reference is ETHLIB
`EthLib.Serialization.Der.encodeEcdsaSignature`.

### Signature

```
quic_der_sig_put(src, dst, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `src` | input | 64 bytes holding the 32-byte big-endian scalars `r` and `s`, in that order |
| `dst` | output | 72-byte DER output buffer |
| `written` | output | 8-byte little-endian unsigned encoded length |

### Caller must

- Supply the three accessible extents independently. Each buffer starts at an 8-byte-aligned address.
- Keep both writable extents disjoint from each other, the input, the active code and the callee stack.
- Allow observation of each scalar's count of discarded leading zero octets and whether its retained high octet requires sign padding. The caller uses this encoder for signatures intended for disclosure.

### Function does

- Encodes each 32-byte value as a minimum-length nonnegative DER INTEGER, including zero and the leading sign octet when required.
- Writes the DER SEQUENCE of the two integers, stores its length in `written` and returns status `0`.
- Preserves the destination bytes after the encoded prefix and all input bytes.

### Function never

- Makes an OS call or keeps a supplied pointer after return.

### Limits

- Encoded length ranges from 8 to 72 bytes.
- The nested stack bound is 56 bytes on x86-64 including all return words, 64 bytes on ARM64 and 48 bytes on RISC-V.
- Each invocation calls `quic_der_int_put` twice.

### ABI

- Role: L0.
- Symbol: `quic_der_sig_put`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `src`, `dst`, `written`.

### Formal verification

The [registered `equal` statements](../formal/quic-der-sig-put.md) bind both
calls to the same target's checked INTEGER encoder.

The [ARM64 proof](../../lean/Proofs/QuicDerSigPutARM64.lean) and
[x86-64 proof](../../lean/Proofs/QuicDerSigPutX86_64.lean) establish
`Baseline.Equal` for Linux, Windows and macOS. The
[RISC-V proof](../../lean/Proofs/QuicDerSigPutRISCV64.lean) covers Linux.
The proofs follow the fetched wrapper instructions through two linked calls
to the checked DER INTEGER encoder and verify register and stack restoration,
the exact encoded bytes
and length, the untouched destination tail, and a bounded trace. The RISC-V
entry predicate requires executable mappings at the two integer return
continuations, offsets 18 and 38. Both offsets lie in the linked ELF's
read-execute segment.

The [independent replay](../../tests/verification/replay_der_sig_put_scoped.sh)
builds the sealed reference, linked INTEGER closure and expected statements
with Lean 4.29.1 and the pinned full ETHLIB sources. For each ISA it checks
the exact theorem types and allowed axioms, runs fresh kernel replay, compares
the model images with the linked binaries, and checks eight reference
vectors. The wrapper and INTEGER images are 112 and 120 bytes on ARM64 and
105 and 95 bytes on x86-64. RISC-V has 72 and 82 body bytes. The replay
also compares both RISC-V fetch extents including their two padding bytes.

Run the replay from a normal checkout with `arm64`, `x86_64` or `riscv64`, the
evidence root containing the sealed archives, and the Lean 4.29.1 binary directory.
The replay stages the proof in a temporary directory and rebuilds the
INTEGER proof against its coordinates in the wrapper's linked build. The
[rebind script](../../tests/runner/rebind_der_int_put_for_der_sig_put.py)
changes only those entry and call coordinates in the staged source. The
repository's INTEGER registration retains the coordinates of its original
linked build.

The linked build is `a594c906f1954fc249d73c1a519a6f508c26b8ad`.
The static audit covers all three incoming sites and both nested sites per
profile. The focused test ran 524,288 cases for each of the seven linked
wrapper and INTEGER body pairs, including zero, maximum values, leading
zero widths, both sign-padding cases and destination tail preservation.

## Function `quic_low_s`

Normalizes the public secp256k1 signature scalar.

### Signature

```
quic_low_s(s) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `s` | state | 32 bytes in the big-endian encoding of the signature |

### Returns

`QUIC_OK` (0) for a normalized scalar and `QUIC_INVALID_ARGUMENT` (2) for zero or a scalar at least the secp256k1 order.

### Caller must

- Supply an aligned, readable and writable 32-byte state buffer. The buffer is disjoint from code, constants and the call stack.
- Reject the host signature on status 2 before invoking signature verification.

### Function does

- Leaves valid scalars through the floor of half the order unchanged.
- Replaces larger valid scalars with the order minus the scalar.
- Leaves the state unchanged on failure.

### Function never

- Makes an OS call or retains the buffer.

### Effects

Writes only the state buffer. The scalar is part of a public signature, so scalar-dependent control flow can be observed.

### Limits

- Stack of its own is 8 bytes on x86-64 (return address included) and 0 bytes on ARM64 and RISC-V.

### ABI

- Role: L0.
- The symbol `quic_low_s` is local to its object.
- Each target uses its core ABI. The first integer argument holds the state buffer pointer and the integer return register holds the unsigned 64-bit status.

### Reference

The [Lean reference](../../lean/Reference/QuicLowS.lean) applies the pinned ETHLIB low-s predicate and scalar negation used when [signing](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Cryptography/Secp256k1/Sign.lean).

### Proofs

The registered `equal` statements cover [ARM64](../../lean/Expected/QuicLowSARM64Baseline.lean),
[x86-64](../../lean/Expected/QuicLowSX86_64Baseline.lean) and
[RV64](../../lean/Expected/QuicLowSRISCV64Baseline.lean).
The linked runner check binds the entry, argument setup, call and continuation.

## Function `quic_cert_alg`

Classifies the DER content of a certificate signature AlgorithmIdentifier.

### Signature

```
quic_cert_alg(content, extent, kind) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `content` | input | pointer to AlgorithmIdentifier content bytes |
| `extent` | input | pointer to the little-endian unsigned 64-bit content length |
| `kind` | output | pointer to one little-endian unsigned 64-bit result |

### Returns

- Status is the unsigned 64-bit value zero for a completed classification. The caller determines support from the stored kind.

### Caller must

- Supply 8-byte-aligned bases for all three buffers and a readable content span of the declared length.
- Supply a writable 8-byte result buffer disjoint from the inputs, active stack slot, and code including the return site.
- Pass the content bytes inside the enclosing SEQUENCE. The certificate parser checks the enclosing DER structure. Its immediate caller stages recognized lengths into an aligned stack buffer.

### Function does

- Stores `QUIC_CERT_P256` (1) for exact ecdsa-with-SHA256 content, `QUIC_CERT_ED25519` (2) for exact Ed25519 content, and zero otherwise.
- Requires absent parameters for both recognized algorithms. Rejects malformed, truncated, overlong, and unsupported identifiers.

### Function never

- Reads past the declared content length, changes either input, or calls another function or the OS.

### Effects

- Writes one 8-byte result to `kind` for every classification.

### Limits

- Own stack footprint is 8 bytes including the return address on x86-64. ARM64 and RV64 use link registers and no stack space.
- Executes at most 20 instructions on x86-64, 24 on ARM64, and 23 on RV64.

### ABI

- Role: L0. Local symbol, core ABI for each ISA under ARCHITECTURE.md §6.
- The argument registers carry `content`, `extent`, and `kind` in that order. The integer return register carries status.

### Reference

The [Lean reference](../../lean/Reference/QuicCertAlg.lean) uses the pinned [ETHLIB AlgorithmIdentifier parser and ECDSA OID](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Libp2p/Tls.lean) and the Ed25519 OID from [RFC 8410 §6](https://www.rfc-editor.org/rfc/rfc8410#section-6).

### Proofs

- `equal` covers the exact result, bounded execution, memory safety, ABI preservation, and the public trace at the linked L0 entry. Expected statements for [x86-64 Linux, macOS, and Windows](../../lean/Expected/QuicCertAlgX86_64Baseline.lean), [ARM64 Linux, macOS, and Windows](../../lean/Expected/QuicCertAlgARM64Baseline.lean), and [RV64 Linux](../../lean/Expected/QuicCertAlgRISCV64Baseline.lean).
- The [formal verification record](../formal/quic-cert-alg.md) describes the scope and replay procedure.

## Function `quic_cert_spki`

Classifies the contents of a SubjectPublicKeyInfo SEQUENCE.

### Signature

```
quic_cert_spki(content, n, kind) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `content` | Input | Unvalidated DER content bytes after the outer SEQUENCE header |
| `n` | Input | One little-endian u64 holding the independent byte count |
| `kind` | Output | One little-endian u64 holding zero, `QUIC_CERT_P256` or `QUIC_CERT_ED25519` |

### Caller must

- Supply eight-byte-aligned buffers. Establish the readable extent of
  `content` independently of its embedded lengths and set `n` to that extent.
  Separate the output from the inputs, stack and code.
- Treat the certificate bytes, count and locations as public.
- Consume the outer SEQUENCE before calling. The two callers stage up to
  89 bytes in the aligned work area and reject empty or longer inputs.

### Function does

- Return status zero. Write zero for a malformed or unsupported encoding.
- Accept the canonical id-ecPublicKey and prime256v1 identifiers followed
  by a BIT STRING with zero unused bits and 65 bytes beginning with 0x04.
  The key begins at offset 24 of the 89-byte content.
- Accept canonical Ed25519 with absent parameters followed by a BIT STRING
  with zero unused bits and a 32-byte key at offset 10 of the 42-byte content.

### Function never

- Validates the public key point or a signature. Those checks belong to the verifier.
- Changes either input, retains pointers, calls another function or makes an OS call.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-cert-spki.md)

### Limits

- The leaf uses the eight-byte return slot on x86-64 and no stack on ARM64 or RV64.

### ABI

- Role: L0.
- Symbol: `quic_cert_spki`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `content`, `n`, `kind`.

## Function `quic_cert_exts`

Reads the extensions of a certificate.

### Signature

```
quic_cert_exts(base, span, outcome) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | aligned backing buffer containing the explicit wrapper's content |
| `span` | input | two little-endian u64 words giving the byte count and initial skip |
| `outcome` | output | three little-endian u64 words giving found, start and stop |

### Returns

- `QUIC_OK` for both acceptance and rejection. The output records the parsing decision.

### Caller must

- Supply eight-byte-aligned buffers. The 16-byte span describes at most 2,048 bytes after a skip of zero to seven bytes. Establish readability independently through the complete input, including the skipped prefix. Neither the cursor nor the exclusive end may wrap.
- Keep the writable 24-byte outcome disjoint from both inputs, code, continuation and stack. The stack must be disjoint from the inputs.
- Supply only public certificate data and lengths.

### Function does

- Requires exactly one DER SEQUENCE filling the span. Each Extension contains a canonical nonempty OID, an optional explicit TRUE and an OCTET STRING. Rejects trailing bytes and any repeated OID, including a repeated noncritical one.
- Requires one libp2p extension (1.3.6.1.4.1.53594.1.1). Applies [the local extension policy](#function-quic_ext_understood) to every other critical extension.
- Writes one and the half-open byte offsets of the libp2p OCTET STRING content relative to `base + skip` on acceptance. An empty value has equal start and stop offsets. Writes three zeros on rejection.

### Function never

- Changes the inputs, retains pointers or makes an OS call.

### Verification

- [Linked `equal` proofs and disclosure for all seven targets](../formal/quic-cert-exts.md)

### Limits

- Each Extension consumes at least seven bytes. The 292-entry duplicate table holds two 16-bit offsets or lengths per entry.
- The x86-64 frame uses 1,360 bytes including its return address and 1,368 bytes at peak including a nested return address. Peak stack use is 1,360 bytes on ARM64 and 1,376 bytes on RV64.

### ABI

- Role: L0.
- Symbol: `quic_cert_exts`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `base`, `span`, `outcome`.

## Function `quic_ext_understood`

Checks whether the local QUIC policy allows an additional critical extension OID. The certificate scanner handles the libp2p extension separately.

### Signature

```
quic_ext_understood(oid, n, understood) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `oid` | input | DER OID content, with an independently accessible extent of `n` bytes |
| `n` | input | u64 little-endian extent |
| `understood` | output | u64 little-endian flag |

### Returns

- `QUIC_OK` (0) for every OID and extent permitted at entry.

### Caller must

- Provide an accessible extent of `n` bytes at `oid`, with an eight-byte-aligned base and a nonwrapping extent. Zero length requires no accessible OID bytes.
- Provide aligned eight-byte buffers for `n` and `understood`.
- Keep the output disjoint from both input regions, executable code and constants, and the callee's stack. Keep both inputs stable through the call.

### Function does

- Writes 1 exactly for DER content encodings of 2.5.29.14, 2.5.29.15, 2.5.29.17, 2.5.29.19, 2.5.29.35, and 2.5.29.37. Writes 0 for every other byte string.
- Reads OID bytes only when `n` is 3. The OID, extent and outcome are public certificate data.

### Function never

- Calls any function or OS service, modifies either input, or retains a pointer.

### Effects

- Writes exactly one eight-byte outcome.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_ext_understood`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: pointers to `oid`, `n`, and `understood`.

### Reference

- The [local Lean reference](../../lean/Reference/QuicExtUnderstood.lean) uses the six OIDs specified in the [pinned certificate documentation](https://github.com/bitminetech/asm-quic/blob/89462ed7ed5d4d2bf10c235847f53cfa0485e811/docs/reference/certificates.md#function-quic_ext_understood).
- [ETHLIB's pinned certificate policy](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Libp2p/Tls.lean#L446-L461) allows only the libp2p OID to be critical. QUIC additionally allows these six OIDs. ETHLIB remains the reference for certificate behavior outside this policy difference.

[Formal verification and replay](../formal/quic-ext-understood.md)

### Proofs

The registered `equal` statements cover [ARM64](../../lean/Expected/QuicExtUnderstoodARM64Baseline.lean),
[x86-64](../../lean/Expected/QuicExtUnderstoodX86_64Baseline.lean) and
[RV64](../../lean/Expected/QuicExtUnderstoodRISCV64Baseline.lean).
The linked runner check binds the entry, argument setup, call and continuation.

## Function `quic_pb_key`

Reads a PublicKey protobuf.

### Signature

```
quic_pb_key(p, n, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `p` | input | unvalidated protobuf byte span |
| `n` | input | little-endian u64 accessible byte count |
| `out` | output | [`PbKeyView`](#type-pbkeyview) |

### Returns

- `QUIC_OK` (0) for a canonical, complete Type-then-Data encoding.
- `QUIC_INVALID_ARGUMENT` (2) when the span violates this encoding.

### Caller must

- Supply the full independently known readable extent at `p` and an aligned readable word at `n`.
- Supply an aligned writable 24-byte record disjoint from inputs, code, constants and the callee stack.

### Function does

- Requires exactly one Type (field 1, wire type 0) followed by exactly one Data (field 2, wire type 2).
- Requires Type and Data length to be one-byte varints below 128. The Data field consumes the remaining input exactly.
- Writes the Type, Data offset and Data length on success. The caller chooses the algorithm.

### Function never

- Changes the output on rejection.
- Reads Data payload bytes or reads past the supplied extent.
- Retains any borrowed pointer or makes an OS call.

### Limits

- Leaf with no local stack. The x86-64 return address occupies eight bytes.
- Retires at most 23 instructions on x86-64, 24 on ARM64, and 21 on RV64GC.

### ABI

- Role: L0. Local to its object.
- Core argument order is `p`, `n`, `out`.

### Reference

- The [Lean reference](../../lean/Reference/QuicPbKey.lean) uses [ETHLIB's pinned protobuf encoder](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Encoding/Protobuf.lean) and the field order from [libp2p authentication](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Libp2p/Tls.lean).

- The [formal verification and replay evidence](../formal/quic-pb-key.md) covers all seven supported profiles.

### Proofs

The registered `equal` statements cover [x86-64](../../lean/Expected/QuicPbKeyX86_64Baseline.lean),
[ARM64](../../lean/Expected/QuicPbKeyARM64Baseline.lean) and
[RV64](../../lean/Expected/QuicPbKeyRISCV64Baseline.lean).

## Type `PbKeyView`

Identifies the Data field within the caller's protobuf span.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | Type | u64 | Protobuf Type value |
| 8 | Data offset | u64 | Offset from the first input byte, always 4 |
| 16 | Data length | u64 | Count of Data bytes |

### Rules

- The record occupies 24 bytes and aligns to eight bytes. All fields use little-endian order.

## Function `quic_cert_selfsig`

Checks the signature of a certificate with its own key.

### Signature

```
quic_cert_selfsig() -> valid
```

### Function does

- Verifies ECDSA P-256 over the SHA-256 of tbsCertificate, or Ed25519 over tbsCertificate.
- Returns 1 when it verifies, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_cert_selfsig`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the work area in x23, r12, s5; the context of the check in x24, r13, s6.

## Function `quic_host_verify`

Checks the host key signature of the libp2p extension.

### Signature

```
quic_host_verify() -> valid
```

### Function does

- Takes a SignedKey whose PublicKey is Ed25519, Secp256k1 or ECDSA P-256.
- Verifies its signature of "libp2p-tls-handshake:" || the SubjectPublicKeyInfo.
- Uses Ed25519 over the message, or ECDSA in DER over its SHA-256.
- Takes a secp256k1 s above n / 2 as n - s.
- Returns 1 when it verifies, else 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 192 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_host_verify`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the work area in x23, r12, s5; the context of the check in x24, r13, s6.

## Function `quic_der_wrap`

Writes one low-tag-number DER element at a byte offset within a caller-owned buffer.

### Signature

```
quic_der_wrap(src, args; dst, written) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `src` | input | Aligned byte buffer containing the payload |
| `args` | input | Aligned 32-byte DER wrap arguments |
| `dst` | output | Aligned byte buffer with room for the DER element |
| `written` | output | Aligned little-endian u64 |

The `args` layout is:

| Byte offset | Size | Field |
|---|---|---|
| 0 | 1 | DER identifier octet |
| 1 | 7 | Ignored padding |
| 8 | 8 | Content byte count, little-endian u64 |
| 16 | 8 | Source byte offset, little-endian u64 |
| 24 | 8 | Destination byte offset, little-endian u64 |

### Returns

Status 0. The length in `written` is the number of bytes appended, including the identifier and length octets.

### Caller must

- Align each buffer base to eight bytes. Establish their accessible extents independently of the argument fields and keep them valid throughout the call.
- Supply a content count from 0 through 65,535. The content window starts at the source offset and must fit the source extent. The encoded window starts at the destination offset and must fit the destination extent. Offsets and windows must be nonwrapping.
- Supply a nonzero identifier with a low tag number from 0 through 30 in its low five bits.
- Keep each writable extent disjoint from all other arguments, code, constants and callee stack. The caller grants exclusive write access to the destination and length buffers throughout the call.
- Treat the count and byte offsets as public for sizing and invocation. Publish the encoded tag and payload only where the caller's policy allows it.

### Function does

- Writes the identifier, the minimum-width definite DER length and exactly the declared source bytes.
- Writes the length of the encoded element and preserves every byte outside the encoded destination window and the length output.

### Function never

- Reads output contents, accesses reserved argument padding or writes either input buffer.
- Calls another function, makes an OS call or retains a buffer pointer.

### Effects

The count, addresses and offsets determine the control flow and accessed addresses. The identifier octet and payload influence the encoding.

### Limits

- The header occupies 2 bytes for 0–127 content bytes, 3 for 128–255, and 4 for 256–65,535.
- No stack allocation. x86-64 reads its 8-byte return address.
- At most 40 + 4 times the content count retired instructions on ARM64, or 40 + 6 times the content count on x86-64 and RV64.

### ABI

- Role: L0. The symbol is local to its object.
- Argument order `src`, `args`, `dst`, `written`. The status is returned in the core ABI integer return register.

### Reference

The [Lean encoder](../../lean/Reference/QuicDerWrap.lean) follows [ITU-T X.690 §§8.1.2, 8.1.3 and 10.1](https://www.itu.int/rec/T-REC-X.690-202102-I/en). For every permitted identifier and content length, the [round-trip theorem](../../lean/Requirements/QuicDerWrap.lean) proves that the [pinned ETHLIB header reader](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Serialization/Der.lean) accepts the encoding and recovers the identifier and content bounds.

### Proofs

The registered `equal` statements cover [x86-64](../../lean/Expected/QuicDerWrapX86_64.lean),
[ARM64](../../lean/Expected/QuicDerWrapARM64.lean) and
[RV64](../../lean/Expected/QuicDerWrapRISCV64.lean).

## Function `quic_cert_build`

Builds our self-signed certificate in the state (libp2p TLS spec).

### Signature

```
quic_cert_build()
```

### Function does

- Uses the template of the test vectors of the spec: version 3, ecdsa-with-SHA256, issuer and subject O=libp2p.io serialNumber=1, valid from 1975 to 4096.
- Takes a random serial number.
- Takes the P-256 key of the state.
- Adds the libp2p extension: the host key protobuf and its signature of "libp2p-tls-handshake:" || the SubjectPublicKeyInfo.
- Signs with Ed25519, or with secp256k1 ECDSA over SHA-256 in DER.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 1568 bytes on x86-64 (return address included), 1568 bytes on ARM64, 1584 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `quic_cert_build`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the state in x27, r15, s9.

## Type `CertInfo`

What a checked certificate holds.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes the caller gives: at least 224 |
| 8 | `kind` | u64 | `QUIC_CERT_P256` or `QUIC_CERT_ED25519` |
| 16 | `key` | 72 bytes | The key of the certificate: 65 bytes 0x04, x, y, or 32 bytes; then zeros |
| 88 | `host_len` | u64 | Bytes of the host key |
| 96 | `host` | 128 bytes | The PublicKey protobuf of the host key |


## Test vectors

- libp2p TLS spec
  - File: libp2p-tls.bin, the 4 certificates of the spec, from [tests/generator/vectors.py](../../tests/generator/vectors.py).
- Generated certificates
  - File: cert-generated.bin, from [tests/generator/vectors.py](../../tests/generator/vectors.py).
  - Expected results: the certificate checks in the generator, including rejection of a validly signed PublicKey with Data before Type.

## Results

<!-- CI generates the tick table for each function here. -->

### `quic_cert_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `quic_cert_check`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_der_next`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_der_take`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_bytes_is`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_der_digits`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_der_time`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_der_int_get`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_der_sig_get`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_der_int_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_der_sig_put`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_low_s`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cert_alg`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cert_spki`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_cert_exts`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_ext_understood`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_pb_key`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cert_selfsig`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_host_verify`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `quic_der_wrap`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `quic_cert_build`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
