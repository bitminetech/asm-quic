# PublicKey protobuf parser verification

`quic_pb_key` takes a byte span, a pointer to its independently supplied
little-endian u64 accessible extent, and a pointer to an aligned 24-byte
output record. Status zero publishes the Type, the input-relative Data
offset (4), and the Data length as three little-endian u64 words. It
requires exactly one Type followed by exactly one Data. Type and Data
length must each fit a one-byte varint and the Data must consume the
rest of the span. Status two preserves the whole output. The caller
selects the algorithm and resolves the relative Data offset after success.
[Function contract](../reference/certificates.md#function-quic_pb_key)

The reference uses ETHLIB's actual `encodeRecords` and compares the
complete input to the canonical encoding. It takes field order from
`authenticateHost` and applies the QUIC one-byte limits.
`Quic.PbKey.reference_correct` proves agreement with the independent
header-and-extent requirements for every input.
[ETHLIB protobuf](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Encoding/Protobuf.lean)
[ETHLIB libp2p authentication](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Libp2p/Tls.lean)
[Reference](../../lean/Reference/QuicPbKey.lean)
[Reference theorem](../../lean/Proofs/QuicPbKeyReference.lean)

| ISA | Theorems under `Quic.PbKey` | Expected type | Fetched execution |
| --- | --- | --- | --- |
| ARM64 | `ARM64.linux_equal`, `ARM64.macos_equal`, `ARM64.windows_equal` | [ARM64](../../lean/Expected/QuicPbKeyARM64Baseline.lean) | [Proof](../../lean/Proofs/QuicPbKeyARM64.lean) |
| x86-64 | `X86_64.linux_equal`, `X86_64.macos_equal`, `X86_64.windows_equal` | [x86-64](../../lean/Expected/QuicPbKeyX86_64Baseline.lean) | [Proof](../../lean/Proofs/QuicPbKeyX86_64.lean) |
| RV64GC | `RISCV64.linux_equal` | [RV64GC](../../lean/Expected/QuicPbKeyRISCV64Baseline.lean) | [Proof](../../lean/Proofs/QuicPbKeyRISCV64.lean) |

Each theorem proves the full `Quic.Baseline.Equal` contract at the core entry.
The public observation contains invocation addresses, the return continuation,
the accessible extent, and up to four header bytes. The proof permits arbitrary
Data bytes and the leaf does not read them. It establishes rollback, the
output and memory frame, ABI preservation, exact public traces and bounded
execution. The x86-64 model uses flat memory and the stack return word.
ARM64 uses the permission-aware machine model. RV64GC uses Sail instruction
fetch, execution and RAM mapping, with live memory reads and stable
permissions anchored to the guest and protected footprint. At entry the
caller supplies stable accessible inputs and disjoint writable output, and
the loader supplies the mapped image and return continuation.

## Linked executables

At assembly revision `fe988e3b4fb55c6c1990325b51d74f115b0f57bf`, each runner
contains one direct call from `quic_host_verify` and the leaf contains zero
calls. The linked check verifies the image, decoded instruction boundaries,
incoming branches, caller argument setup, direct call and continuation.
The RV64GC symbol is 70 bytes and the model includes two additional bytes
(`13 00`) for the final maximum-width fetch at a compressed return.

| Runner | Entry | Call | Symbol bytes |
| --- | --- | --- | ---: |
| linux-arm64 | `0x24b410` | `0x24b880` | 104 |
| linux-riscv64 | `0x50f50` | `0x51324` | 70 |
| linux-x86_64 | `0x23aff0` | `0x23b443` | 85 |
| macos-arm64 | `0x10000bf40` | `0x10000c3b0` | 104 |
| macos-x86_64 | `0x10000c530` | `0x10000c983` | 85 |
| windows-arm64 | `0x1400151f0` | `0x140015660` | 104 |
| windows-x86_64 | `0x140016a00` | `0x140016e53` | 85 |

## Scoped replay and vectors

The replay builds separately sealed expected and ETHLIB sources with Lean
4.29.1, pinned ISA oleans (`put24-arm64-f237434`, `put24-x86-3a1ce9d` and
`put24-riscv64-4d891dd`), and fresh candidate oleans. The external ETHLIB
overlay contains five source modules from
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`, with two proof-only dependent-if
rewrites in `Base/Bytes.lean` for Lean 4.29.1. Invoke the replay with the ISA,
evidence root and pinned Lean bin directory. The linked checker takes the
evidence root and manifest-pinned LLVM objdump.
[Scoped replay](../../tests/verification/replay_pb_key_scoped.sh)
[Linked checker](../../tests/verification/check_pb_key_linked.py)

All seven profile theorem statements passed comparison against the sealed
expected types. Each profile uses only `propext`, `Quot.sound` and
`Classical.choice`. The reference proof uses `propext` and `Quot.sound`.
Fresh kernel replay passed on all three ISA roots, and the model images
matched their seven linked executables.

The Lean reference and each available runtime (Linux ARM64, Linux RV64GC,
Linux x86-64 and macOS ARM64) passed 262,575 focused cases. They cover every
Type and Data-length byte, short and long spans, every field-key byte,
reversed fields and duplicates. The C harness also checks memory sentinels.
Integrated certificate suites passed with ABI and stack checks on the same
four profiles, using generator revision `7c557fea459d773590e6a294f1822169d558307f`.
That revision changes the reversed-fields case to rejection. The independently
random RSA fixture retains the same expected result.
[C fixture](../../tests/runner/pb-key/vectors.c)
[Lean fixture](../../tests/runner/lean/QuicPbKeyVectors.lean)

| Artifact | SHA-256 |
| --- | --- |
| `trusted/artifacts-fe988e3/runners.json` | `73c4a5eb9ba1305b0b9248e07191eb01a03d7e8532181b055c2cb43f57f693f0` |
| `integration/quic-pb-key-linked-fe988e3.json` | `ef853bfa2594fcdb7cffbed9dafc413a63e4f931e09e05ad585f3ae699670ce9` |
| `trusted/pb-key-reference-33d525e/source.tar` | `3fd7fd58e29be2ff354d5255a870d10c75df9329d6cfb914164ff541795d2286` |
| `trusted/pb-key-expected-f0ab21f/source.tar` | `e8c23ff09d40aa7646640aa6391713ca74dd56ffa3081cb59bb3525de09b076e` |
| `trusted/pb-key-ethlib-c8ebfed/source.tar` | `6dce46a473bb85f19bec6ae4e514434861e40c00d7bedffd7ed0851226288233` |
| `quic-pb-key-agent/vectors/cert-generated.bin` | `ff94327d1f0e822261fb9826697a372e75b6af025419a0014268e56ace267e13` |
| `tests/runner/pb-key/vectors.c` | `07cfc1214068e4290fd7e5dc42c25351f8907087c84e3436b62355fe847a6b69` |
| `quic-pb-key-agent/replay-linked.log` | `70bf82589656485557bee418601f262bda10dea45033ae3f50455a63e8f1fdf2` |
| `quic-pb-key-agent/focused-fe988e3/linux-arm64.log` | `8cce8989c087b83b33b7f42e21255edd1d416b842e6ba9333bbb5e3d9418a8a1` |
| `quic-pb-key-agent/focused-fe988e3/linux-riscv64.log` | `f78adb9a25e0e1ad0afd1754beaf2f22eac4818c04917838b5653527744f7c1c` |
| `quic-pb-key-agent/focused-fe988e3/linux-x86_64.log` | `a3bd4e95f79e9af9da75ae916048c6caee6e5e19eedc7f12669dfcd02c05f41f` |
| `quic-pb-key-agent/focused-fe988e3/macos-arm64.log` | `807cb05434b2703091856f5c1abc5d7e886819c17cfcac8b3d48e2c559e70bdf` |
| `quic-pb-key-agent/replay-arm64.log` | `2eaa593c15f8576738973452aa81bd3f839c1a391c1ce6cc7d1c62fc3a24c741` |
| `quic-pb-key-agent/replay-x86_64.log` | `0eda44ebeb1e22bf7cee1e06da754cd6166ae6fd9ee080dcc538825417897100` |
| `quic-pb-key-agent/replay-riscv64.log` | `f6012f1ee42ce5e11b2fa4099ced1bc8a1ad79f5928c15fc10d09cfcd26f7874` |
