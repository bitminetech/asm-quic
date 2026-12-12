# quic_on_vn verification

The [QUIC Version Negotiation requirements](../reference/packets.md#function-quic_on_vn) use the Version Negotiation format from RFC 9000 §17.2.1 and the client handling rules from §6.2. The v1 dial failure directly updates the eight fields written by the previous drain-and-expire path. The local routine has one caller and is a leaf on all three ISAs. The caller keeps the version-list pointer across connection lookup and borrows a local eight-byte extent word for the call.

## Reference and verification status

- Independent reference and requirements commit `8c05df7f5c3c9088114cff215750c5fc84b97f9e`.
- Sealed two-file source archive SHA-256 `656303ee116119855b4b714d777bd19be3d5e7e98edf25fd3796138406512195`.
- Assembly commit `c941c4b1a76fe982f97a7a3d01413433edc62eb8`.
- [`referenceWrites_eq`](../../lean/Proofs/QuicOnVNReference.lean) proves the wire-byte scan and terminal writes agree with the imported EthLib decoder and the transport reference.
- The [ARM64 proof](../../lean/Proofs/QuicOnVNARM64.lean) and [x86-64 proof](../../lean/Proofs/QuicOnVNX86.lean) establish `Baseline.Equal` on Linux, macOS and Windows. The [RV64 proof](../../lean/Proofs/QuicOnVNRISCV64Equal.lean) establishes the same contract on Linux. Each proof covers first-return execution from live instruction bytes, whole-memory equality to the reference, the ABI frame, the exact public trace, the access footprint and the instruction bound.
- Independent source rebuilds, `CheckScoped` provider and statement checks, fresh kernel replay and linked byte comparisons passed on all seven profiles. The only axioms in each theorem are `propext`, `Quot.sound` and `Classical.choice`.
- The [RV64 decode proof](../../lean/Proofs/QuicOnVNRISCV64Decode.lean) connects all 41 linked encodings to Sail fetch and retirement, including split fetches. RV64 reads use the live mapped bytes. Stores use the invocation’s ordinary RAM grants and preserve the protected footprint for subsequent fetches.

| Sealed source archive | SHA-256 |
|---|---|
| ARM64 expected closure | `2d47b8c9ac5bb44884d3258edd427bf66f31697d2fe3c01292bd74301c0ed67e` |
| x86-64 expected closure | `cc7cd190163b83821907d15ac113b6b624f3d724a733cca79a79e766885f7790` |
| RV64 expected closure | `e5175916093917a0cdc2d36e7b7955397770c14d43301bd8a8914aeb1d077681` |
| Lean 4.29.1 EthLib-compatible source closure | `2c96f5b2530fa8ad4edbd82fd10970c3853226acb80ea441b34f0e387e344c3b` |

Rebuild and replay the seven profile proofs using the sealed sources, pinned models and linked images.

```sh
tests/verification/replay_on_vn.sh "$trusted" "$lean_bin" arm64
tests/verification/replay_on_vn.sh "$trusted" "$lean_bin" x86_64
tests/verification/replay_on_vn.sh "$trusted" "$lean_bin" riscv64
```

| Replay log under `quic-on-vn-agent/` | SHA-256 |
|---|---|
| `on-vn-arm64-replay-final.log` | `d9e515c1e7e78c560c454f4c23770aecd3d5f751865cd0a8fd9cc7e7e8b79609` |
| `on-vn-x86_64-replay-final.log` | `fb4339c1470108bd98ce450f161d3fbac53f94b761be20574595bf042319fd54` |
| `on-vn-riscv64-replay.log` | `999db61a54dccbdbb83a87d692801c6592eff2979cf11f9601135299330dcc46` |

All three replays include [6,192 Lean reference vectors](../../tests/runner/lean/QuicOnVNVectors.lean) spanning the same lengths, list patterns and connection states as the linked fixture.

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

The seven-profile runner manifest SHA-256 is `ad1969c9d2b15c49ce0c4429ee780b452c360769120b6a5692ebc39fa6d38886`. The linked audit manifest SHA-256 is `d27881cd31039a4959870241b9a6aa2c5f16f404af8a34e43e593b7b1232fe1e`. It reports each caller's setup bytes, call target and continuation, plus all internal branch targets. The 138-byte RV64 fetch image includes two additional linked bytes used by the Sail fetch granule. Its SHA-256 is `531d370f7cedaeda05647e60bad34f194fcbb3b1ea88e96701577554567c5178`.

| Profile | Entry VA | Call VA | Function SHA-256 | Linked artifact SHA-256 |
|---|---|---|---|---|
| linux-arm64 | `255460` | `255000` | `edb0c59d4559fd3abd7128ff045bb0d4ae4144b6118d387cfce54d1e4fc3e4bc` | `95b043128dae043de030674186bfb2d972b894a331b5f5a94ed06f3b836e310d` |
| linux-riscv64 | `595f0` | `5922a` | `861958f11ee9359701337ea148515c902174958ad6212c404d7cfbf53c22d358` | `77fe502f0c2ddb5930d8c3ec0446eeca259d0a1c607768539fa65bbcdf100542` |
| linux-x86_64 | `245060` | `244c95` | `092d456dc7f93fd7c0681414479476a61f25383e23f52a5f56d26d52d7ab5be6` | `2eb291195eba4d9b7f20855c2686416b950143c2cc0ef8e3f6ba161496800fcc` |
| macos-arm64 | `100015f50` | `100015af0` | `edb0c59d4559fd3abd7128ff045bb0d4ae4144b6118d387cfce54d1e4fc3e4bc` | `2af07bf93dc531733bdd6e9295d1fbb5f28c98515b6a8b9de1a68fc692f4891e` |
| macos-x86_64 | `1000165a0` | `1000161d5` | `092d456dc7f93fd7c0681414479476a61f25383e23f52a5f56d26d52d7ab5be6` | `5bb4d64a16c834a3e263d59badbae6fe0e3e742d40df6bb3b8cfbf96fdae49f4` |
| windows-arm64 | `14001f200` | `14001eda0` | `edb0c59d4559fd3abd7128ff045bb0d4ae4144b6118d387cfce54d1e4fc3e4bc` | `6767466f250bfcd01ed1a4b793da621baa3c339aa435e228c088f2e7d54c4974` |
| windows-x86_64 | `140020a70` | `1400206a5` | `092d456dc7f93fd7c0681414479476a61f25383e23f52a5f56d26d52d7ab5be6` | `cc6a4efcbe068324e08b7a01ae91217b5fe549959421a762d70b018a476fefd2` |

The [focused fixture](../../tests/runner/on_vn_vectors.c) has SHA-256 `c5bb5c7291e8db4286be9372494ca3874ef1ef1d019a52d10ed5d2d97723b604`. Linux x86-64, ARM64 and RV64 and macOS ARM64 passed all 49,536 cases per profile. The fixture crosses lengths 0 through 128, eight byte alignments, six version-list patterns and eight connection conditions. It checks the status, entire connection record, untouched input buffers and guard words. The Linux harness globalized only the local symbol for test linkage and compared the complete original and globalized text sections.

The [exact-byte harness](../../tests/verification/check_on_vn_linked_bytes.sh) also passed all 49,536 cases for each of the seven linked profiles. It copies each sealed function body into an ELF test harness, compares the linked test section with the sealed bytes, and invokes the private core ABI. The x86-64 bodies run natively on Linux. The ARM64 and RV64 bodies run through QEMU user mode. The harness exercises the local routine. The original linked caller and its continuation are covered by the linked audit. The `on-vn-linked-vectors.log` receipt SHA-256 is `1116f24737f992226e10c3cca0a07b01e661c8a52b7bef41b0c74e8fcce7be8e`.

```sh
tests/verification/check_on_vn_linked_bytes.sh "$trusted/quic-on-vn-images-c941c4b" \
  "$llvm_bin" "$llvm_objcopy" "$qemu_aarch64" "$qemu_riscv64"
```
