# quic_on_vn verification

The [QUIC Version Negotiation requirements](../reference/packets.md#function-quic_on_vn) use the Version Negotiation format from RFC 9000 §17.2.1 and the client handling rules from §6.2. The leaf updates the eight connection fields used by the v1 dial failure. Its single caller on each profile, `quic_on_datagram`, rounds the validated wire cursor down to an eight-byte boundary inside the datagram. The callee receives that aligned slice, the connection, and a 16-byte descriptor containing the list byte count and its offset from the slice base. The descriptor reuses two receiver stack words. The caller keeps both the DCID lookup and CID copy staging regions.

## Reference and verification

- Independent reference commit `8c05df7f5c3c9088114cff215750c5fc84b97f9e`, source archive SHA-256 `656303ee116119855b4b714d777bd19be3d5e7e98edf25fd3796138406512195`.
- Assembly commit `3e5ab1065eba131fdbf75768f2887c974e04e29f`.
- ARM64 and x86-64 expected statement commit `d5523560f0fa99a16c77d6ea7f0c2b0cf20863ed`. The RV64 expected statement includes the linked fetch tail corrected in `00a0ef193fe0e69c7914e2f4c84419641ca73968`.
- [Reference bridge](../../lean/Proofs/QuicOnVNReference.lean) proves that the byte scan and terminal writes agree with the pinned EthLib decoder and the transport reference.
- [x86-64](../../lean/Proofs/QuicOnVNX86Aligned.lean) and [ARM64](../../lean/Proofs/QuicOnVNARM64Aligned.lean) establish `Baseline.Equal` for Linux, macOS and Windows. [RV64](../../lean/Proofs/QuicOnVNRISCV64Aligned.lean) establishes `Baseline.Equal` for Linux.
- The aligned entry model checks the descriptor and the independently established datagram capacity. It covers the fetched cursor calculation, complete connection result, ABI frame, exact public trace, memory footprint and first return within `42 + 12 * listBytes / 4` modeled instructions.
- Public observations include the effective cursor, list bytes, connection role and state, Retry and protected-packet gates, and fetch, read and write addresses. The aligned base and offset are determined by the cursor because the offset is in `0..7`. Other connection values stay outside the public trace key.
- RV64 checks the two cursor instructions and the 41 scan and commit instructions through Sail fetch and retirement, including split fetches. The ordinary RAM grants cover the guest access addresses and read current mapped memory. Stores preserve the protected footprint used by subsequent fetches.
- The replay independently rebuilds each sealed expected closure and each proof. `CheckScoped` checks theorem identity and type, and confirms the axiom set is `propext`, `Quot.sound` and `Classical.choice`. Fresh kernel replay and exact linked byte comparisons cover all seven profiles.

| Sealed source archive | SHA-256 |
|---|---|
| x86-64 expected closure | `83c03be4af9d61d67e4244e8b8dd0675f4dde9d8d79ef1d1df528e1ff340b4f9` |
| ARM64 expected closure | `b9836adba5df9ded737e646a1e9becd92e015a53a21e8714c66cdf50678b67ce` |
| RV64 expected closure | `a7b5cfcb4acffa3a9869110f9faf37601cf81bec7303abe6c9f77aee70ff18c5` |
| Lean 4.29.1 EthLib-compatible source closure | `2c96f5b2530fa8ad4edbd82fd10970c3853226acb80ea441b34f0e387e344c3b` |

```sh
tests/verification/replay_on_vn.sh "$trusted" "$lean_bin" x86_64
tests/verification/replay_on_vn.sh "$trusted" "$lean_bin" arm64
tests/verification/replay_on_vn.sh "$trusted" "$lean_bin" riscv64
```

| Replay log under `quic-on-vn-aligned-agent/` | SHA-256 |
|---|---|
| `on-vn-aligned-x86_64-expanded.log` | `d49e6cb3b0c88709a61fe828f7145326e2ed25d46d2d33104a69140468f77d6b` |
| `on-vn-aligned-arm64-expanded.log` | `96e557cfdd460704de359eaeba602b5e6f9dc2f55eb5f1f58c7c3ec61fad9e98` |
| `on-vn-aligned-riscv64-corrected.log` | `81f5da6bbde0fdc399db13fcf8f973dd3a590eb93575bcc1eef7c33e57a73397` |

The [Lean reference fixture](../../tests/runner/lean/QuicOnVNVectors.lean) checks 6,384 semantic cases against independent expected results. The reference fixture needs a 64 MiB Lean and process stack to interpret the largest inputs with the pinned recursive decoder. This is a host verification setting.

The replay imports the reviewed ISA model oleans under `trusted/put24-x86-3a1ce9d`, `trusted/put24-arm64-f237434` and `trusted/put24-riscv64-4d891dd`. It builds the RV64 ordinary RAM model sources independently from the RV64 expected archive.

## EthLib dependency closure

The [pinned EthLib source](https://github.com/bitminetech/ethlib/tree/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec) uses Lean 4.36.0. For Lean 4.29.1, compile the six-file dependency closure below in the listed order and put its output directory first on `LEAN_PATH`. Build from a copy outside the pinned checkout. In the copied `EthLib/Base/Bytes.lean`, replace `dite_eq_left h` on line 131 with `dif_pos h`, and replace `dite_eq_right h` on line 133 with `dif_neg h`. Both changes are proof theorem names in `xorByteArray_size`. The compatible file SHA-256 is `56f4cb6b2cd7f5901af393bc15ea7ac13bb59a668ca7802beb9307522174a5ef`.

| Source under `EthLib/` | Original SHA-256 |
|---|---|
| `Base/ByteOrder.lean` | `79237e22bd0686015131334e403955e5b2e178dd89d391cb20aeede85fd92cfd` |
| `Base/Bytes.lean` | `2dfdb04016ba5e7516e3740e99ff9f2238c572e3df3896c851376bf35481984b` |
| `Networking/Encoding/ByteReader.lean` | `194c3fedfeb3ea122144e086bd7e8e87ea1d8d7be6f28ea4fb6584811328f18f` |
| `Networking/Quic/Varint.lean` | `cf57a2e482e5c9de160293623e8cfdb555f37e9ac769cfe32c9bf4622cfa1636` |
| `Networking/Quic/Wire.lean` | `299ad2a2aee0ee145c35b41988e06b537febbf59856eb29616a769c5fd011a17` |
| `Networking/Quic/Packet.lean` | `6a3b8e9a3868ff314d321b4895f2efe5b944395c6280d315d476e5c8c71380ac` |

## Linked builds and focused vectors

The runner manifest SHA-256 is `05d31b361c16cdc56adf20eb37104f816dc511299d4edda1d598ff4af64630f6`. The linked audit manifest SHA-256 is `4ea7eecec65bf123d63d05dba8b70bc787900cafd7166b866b30ee92401cec11`. The extended caller setup audit SHA-256 is `6c60ccd14d8dd42e8593fe939d34af6d7ff132c7eeca3766eadb76a88e5db4a4`. These records report the argument setup, direct call target, continuation and branch targets. The RV64 function occupies 144 bytes. Its 146-byte fetch image retains the first two bytes of the following linked instruction in the Sail granule model and has SHA-256 `e95ed0df4e6b338d6b8cc420a902331bf85c833ba6d05c8a066acf3f353e966c`.

| Profile | Entry VA | Call VA | Function SHA-256 | Linked artifact SHA-256 |
|---|---|---|---|---|
| linux-arm64 | `255640` | `255104` | `141aa944b354f8236d80fc5b27339ffab968170f3e798e5da45f02356ee2fb4f` | `eeaf48d6bc473b534fdc21dc64c09925de06dfc68334d55814134b9a9291ca43` |
| linux-riscv64 | `59650` | `591b6` | `1e88baa0745b65d71577d6b2629e2176601fefff2be071cd1c21a7bb75990da2` | `494ecbf6bb384a52e50cf85b4b72f38844d257dd0e038972317fb11ad7fb2415` |
| linux-x86_64 | `245580` | `2450d0` | `d175545226e6d8699781b0fbbea2b2a72e51b42a3fa1d618e7a2f2889257a167` | `e6706c898dae3cad7cbd384264a2cc9a1ab1d4e4880d20b7ec56984f8ffe3ab7` |
| macos-arm64 | `1000164f0` | `100015fb4` | `141aa944b354f8236d80fc5b27339ffab968170f3e798e5da45f02356ee2fb4f` | `07232f22d19003da0086581bd2a15fdc1b1e9346c2a3c549474ec52e06c60f45` |
| macos-x86_64 | `100016f00` | `100016a50` | `d175545226e6d8699781b0fbbea2b2a72e51b42a3fa1d618e7a2f2889257a167` | `371b8103b59487e0a71f57aaab14914ccbbb176178c394f20a70b1d9c1b8f240` |
| windows-arm64 | `14001f7a0` | `14001f264` | `141aa944b354f8236d80fc5b27339ffab968170f3e798e5da45f02356ee2fb4f` | `f68af344da03586d7b4d68bcc4c63e105eed81ddcf373102a32e8fe2fdf28213` |
| windows-x86_64 | `1400213d0` | `140020f20` | `d175545226e6d8699781b0fbbea2b2a72e51b42a3fa1d618e7a2f2889257a167` | `a708b7e03e2928150f17d80fe39c97310b6c36097b750d7702d213c6ed0ca432` |

The [focused fixture](../../tests/runner/on_vn_vectors.c) has SHA-256 `229a74416ac10db3c5abba779f5924a212faca69b0e834e5773dd9dc540b6a2d`. It crosses lengths 0 through 128 and the lengths 65524, 65528, 65532 and 65535 with eight physical wire offsets, six list patterns and eight connection conditions. It checks status, the entire connection record, both input words, the datagram bytes and guard words.

Linux x86-64, ARM64 and RV64 and macOS ARM64 passed 51,072 focused cases per profile. The [exact-byte harness](../../tests/verification/check_on_vn_linked_bytes.sh) also passed 51,072 cases for each of the seven linked profiles under Linux ELF harnesses. The x86-64 bodies run natively on Linux. The ARM64 and RV64 bodies run under QEMU user mode. The original linked caller and continuation are covered by the static audit. The isolated linked-body vector receipt SHA-256 is `5b4008fd888f6fd796c723389b5d28b478ca7a4dc3c384e0f6c3f9b7a22a16ba`.

```sh
tests/verification/check_on_vn_linked_bytes.sh "$trusted/quic-on-vn-images-3e5ab10"   "$llvm_bin" "$llvm_objcopy" "$qemu_aarch64" "$qemu_riscv64"
```

The trust boundary includes the pinned ISA models, Lean kernel, linker and artifact extraction tools, and the loader's recorded address mapping. The platform and caller supply live memory permissions and the independent extents. The isolated ELF harness checks private core execution of the seven linked bodies. The static audit checks caller instructions and link placement across seven profiles. The full receiver suites ran on Linux x86-64, ARM64 and RV64 and macOS ARM64.
