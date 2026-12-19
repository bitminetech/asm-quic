# quic_tls_append verification

The [TLS append contract](../reference/tls.md#function-quic_tls_append) describes the bounded transcript operation used by `quic_crypto_out` and `quic_append_in`. The three core ABI arguments are the transcript, the aligned source base and the aligned 16-byte descriptor. The descriptor gives a little-endian byte count and an offset relative to the source base. The caller establishes the full readable extent independently of these two words. The callee forms the cursor, checks the old count against 7,440 and the requested count against the remaining room, then copies the message and publishes the new length. Rejection preserves every memory byte.

The [Lean reference](../../lean/Reference/QuicTlsAppend.lean) and [bridge](../../lean/Proofs/QuicTlsAppendReference.lean) cover ordinary `EthLib.Transcript.append` and append after a caller-installed HelloRetryRequest `message_hash` prefix. The caller validates handshake framing, order and retry state before invoking the helper. The call borrows stable readable memory and requires exclusive ownership of the entire transcript.

The outbound call uses a zero cursor offset. Its callers use the aligned TLS construction buffer or the aligned CertificateRequest constant. The six inbound calls use the aligned window containing the current handshake message of an independently bounded CRYPTO receive block. Rounding the validated cursor down to a multiple of eight stays within that aligned allocation. The descriptor carries the exact offset to the original four-byte header and the validated header-inclusive count. The wrapper tail jumps with the existing continuation, and both dispatch paths translate shortage to the TLS internal alert.

## Statements and assumptions

- [ARM64](../../lean/Proofs/QuicTlsAppendARM64Aligned.lean) and [x86-64](../../lean/Proofs/QuicTlsAppendX86_64Aligned.lean) provide `linux_aligned_equal`, `macos_aligned_equal` and `windows_aligned_equal`. [RV64](../../lean/Proofs/QuicTlsAppendRISCV64Aligned.lean) provides `linux_aligned_equal`. They prove the [shared baseline](../../lean/Proofs/Baseline.lean) for the independently sealed models.
- The proofs cover fetched execution to first return, transcript contents, rollback, the register frame, memory bounds, borrows, the public trace and absence of external effects. The verified fetched prefix combines base and offset before the unchanged copy body. The bounds are 16 plus four instructions per byte on ARM64, 15 plus six per byte on x86-64, and 16 plus six per byte on RV64.
- The stack footprint is an eight-byte return address on x86-64. The models assume the common core calling convention and a mapped executable continuation. In RV64, instruction fetches and reads use the current guest RAM. Grants are anchored to the invocation's mapped memory, protected physical footprint and nonscratch controls. The RV64 proof uses [ResidentFrame](../../lean/Models/RISCV64Resident.lean) to track the backing of each initially present RAM byte. It proves that the prefix, byte stores and final count store preserve this backing through return. The platform supplies the mappings, permissions and exclusion of output aliases.
- Public controls include entry and return addresses, the argument and stack addresses, the caller's extent, the cursor offset and both count words. Message bytes and existing transcript bytes stay secret. Observations record instruction and data addresses and widths. The authorized disclosure is the copied payload to the owned transcript and the status. The timing model uses the baseline's ordinary instruction cost.

## Sealed inputs and replay

| Artifact | SHA-256 |
|---|---|
| Independent reference `trusted/tls-append-reference-72fa4b7/source.tar` | `c78791a8f9d72dc4fa1747776057271ec63b39ccc69ea0f0efa74d5c0a572293` |
| Candidate-free expectations `trusted/tls-append-aligned-9235c57/source.tar` | `6f01bfb03a470ceb5f9ff93c6c0787f45e4051ef199b661831c3f2f1d9ff8384` |
| EthLib overlay `trusted/tls-append-ethlib-c8ebfed/source.tar` | `14c8a5523ebaff0dbb5701c357611ede83e1b2ce20cfc119075d35c2664c4aff` |
| Runner manifest `trusted/artifacts-990577e/runners.json` | `41f6cd20ffcbbd8b55d339b35eb5aa1a71aee6944c080b66e44f51fe89db8fe2` |
| Linked audit `integration/quic-tls-append-linked-990577e.json` | `94260da2551c7845470506161f4cea3e8e49da3602092de733d46a40c75d19a5` |

The development runners were linked from `990577e03d11a868abdfbbe385223a014e98e429`. The loader contract fixes the relation between linked and live code and continuation addresses. Extraction and mapping checks use pinned LLVM objdump and executable format parsers.

| ISA | Bytes | Function SHA-256 |
|---|---:|---|
| ARM64 | 88 | `181f13d4ef4617b2d9b7952c0a96d74fd608366aeadf43bf9d72ed3d7dbabe80` |
| x86-64 | 72 | `57004dce0483d163778a01194e2c5711b3bb27af940017c554baf50363168eb5` |
| RV64 | 96 | `e8f1b4356186502f4b9ebdc44cb2d21671805fe221f53f51dec853dcc0ce6aa9` |

The sealed ten-module overlay builds the [EthLib transcript](https://github.com/bitminetech/ethlib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Tls/Transcript.lean) at commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The copied `EthLib/Base/Bytes.lean` has a Lean 4.29.1 compatibility edit that uses `dif_pos` and `dif_neg` in the `xorByteArray_size` proof and preserves its statement and executable definitions. The compatible file SHA-256 is `56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef`.

Run the [scoped replay](../../tests/verification/replay_tls_append_scoped.sh) with an independent evidence root and an empty destination.

```sh
tests/verification/replay_tls_append_scoped.sh "$evidence" "$lean_bin" "$output"
```

The replay builds the reference and Expected closure before the candidates, checks the exact theorem types and permitted axioms with `CheckScoped`, rechecks proof dependencies with `leanchecker --fresh`, and binds the function, direct call, six incoming calls and tail transfer to the sealed linked runners. The [reference vectors](../../tests/verification/QuicTlsAppendReferenceVectors.lean) cover the ordinary and retry paths and exercise the added offset cases against the bounded reference.

The fresh source replay on Lean 4.29.1 passed all seven theorem checks and both EthLib bridge checks. All nine use only `propext`, `Quot.sound` and `Classical.choice`. Kernel replay passed on all three ISAs. The RV64 binding includes both halfwords of the final fetched return instruction. The log at `quic-tls-append-aligned-agent/fresh-seven.log` has SHA-256 `566e5d642f4ef596e970ab6fdebe59e00968a5673f26af8348509901dd1bb794`.

## Runtime coverage

The [isolated harness](../../tests/verification/check_core_image_vectors.sh) ran [29,861 in-contract cases and one synthetic `UINT64_MAX` length rejection](../../tests/runner/tls_append_image_vectors.c) on each of the seven exact linked function images. The new cases use offsets 8 through 15 and exercise empty append, one-byte exact fill, a two-byte shortage and maximum-size copy. The isolated runs use native Linux x86-64 and Linux QEMU for ARM64 and RV64. Linked integration suites ran on Linux x86-64, ARM64 and RV64 and on macOS ARM64.

The SHA-256 of `integration/focused-images-990577e/quic_tls_append.log` is `15885ffa01db4fbe8f8adca99471fbbde61758deb7a8a13625b35ee995d43301`.
