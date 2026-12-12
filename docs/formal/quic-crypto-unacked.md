# `quic_crypto_unacked` linked development evidence

The scanner returns the earliest outstanding CRYPTO offset for a packet number space, capped at that space's `SP_CTX_SENT`. The [reference](../../lean/Reference/QuicCryptoUnacked.lean) walks the occupied sent-ring span in logical order and folds the low 48 bits of CRYPTO frame references in live matching records. The [requirements](../reference/recovery.md#function-quic_crypto_unacked) describe the inputs and the [state layout](../../include/state.inc) defines their representation.

The section 6 core ABI takes three pointers. The state supplies the connection and sent ring, the request has two little-endian 64-bit words for the connection offset and packet number space, and the result receives one little-endian 64-bit word. The valid-entry status is zero. The callee has one immediate caller, `quic_on_loss_timer`, on every profile. The caller reuses its local frame for the request and result. Inlining the ring and packet-space address calculations removed the historical calls to `quic_record_at` and `quic_space`. The function is a leaf. x86-64 uses 16 stack bytes including the return address and the saved RBX slot. ARM64 and RV64 return through their link registers.

| Linked profile | Entry | Call site |
|---|---:|---:|
| Linux ARM64 | `0x2532e0` | `0x253298` |
| macOS ARM64 | `0x100013e90` | `0x100013e48` |
| Windows ARM64 | `0x14001d140` | `0x14001d0f8` |
| Linux x86-64 | `0x243170` | `0x24312e` |
| macOS x86-64 | `0x100014770` | `0x10001472e` |
| Windows x86-64 | `0x14001ec40` | `0x14001ebfe` |
| Linux RV64 | `0x57870` | `0x57822` |

| ISA and profiles | Image size | SHA-256 |
|---|---:|---|
| ARM64 Linux, macOS and Windows | 156 B | `b8aae5e5406b59e2efc126eaef1ba1a7b2afbea5ec30b278270fb922be6f2beb` |
| x86-64 Linux, macOS and Windows | 158 B | `cdb332de47178146786bf54a6c084dd476e6cc3d593b96c4b8ad315a8d335139` |
| Linux RV64 | 148 B | `1aca6a84721b317a991bbdeca1b8b7aac89baa76e6462e61eaad94d9e023a1a5` |
| Linux RV64 fetch extent | 150 B | `29ddfa5d87cc0d31ac0b895a17e2801c05a4f162a483cad4c9eda871af56aa9f` |

The integrated suites and two loop rounds passed on Linux ARM64, x86-64 and RV64 and on macOS ARM64. An independent fixture passed 30,393 cases on each of those four profiles. It covered an unallocated empty ring, every count and head for capacities 16 through 18 in all three spaces, dead and unrelated records, mixed reference kinds, packed lengths, high 48-bit offsets, zero, the capped fallback and input and output guards. The same grid passed for each of the seven linked function bodies in a Linux ELF harness.

## Fetched-execution equality

The [ARM64 proof](../../lean/Proofs/QuicCryptoUnackedARM64Equal.lean), [x86-64 proof](../../lean/Proofs/QuicCryptoUnackedX86Equal.lean) and [RV64 proof](../../lean/Proofs/QuicCryptoUnackedRISCV64Equal.lean) derive full `Baseline.Equal` from live instruction fetch, the ISA transition, and the independently defined layout and reference. They establish the status, exact output bytes, memory frame, preserved ABI, exclusive result region, finite work bound, and equality of the public access trace across comparable entries. The public trace depends on input geometry and scan decisions from record liveness, matching space and CRYPTO frame kind. Frame offsets, their packed lengths and the send cursor remain private. The RV64 branchless minimum makes that offset comparison independent of the instruction and access trace. Modeled time is a function of the same public trace. The result discloses the computed offset to its authorized reader. Preparation, invocation timing and how the result is used follow the caller's disclosure policy.

The RV64 machine uses Sail fetch and data accesses through grants on the current guest mapping. The two linked bytes after its body are included in the sealed fetch image. The proof carries forward translation controls and protected physical memory. Its byte-level result frame uses the entry's physical-write and no-synonym conditions.

Rebuild each architecture in a fresh directory with its independent Expected source seal and Lean 4.29.1. Each script takes the evidence root, Lean binary directory, and a new output directory. The scripts check the precise Expected theorem and its axiom closure with `CheckScoped`, replay proof dependencies with `leanchecker --fresh`, compare exact instruction and call-site bytes, and evaluate eight independent reference vectors. All seven checks found only `propext`, `Quot.sound` and `Classical.choice`. The build manifest and static extraction audit identify the linked inputs. The scoped proofs use the sealed model imports and the load association supplied at entry.

- [ARM64 replay](../../tests/verification/replay_crypto_unacked_arm64_scoped.sh)
- [x86-64 replay](../../tests/verification/replay_crypto_unacked_x86_64_scoped.sh)
- [RV64 replay](../../tests/verification/replay_crypto_unacked_riscv64_scoped.sh)

## Evidence inputs

| Artifact | Version or SHA-256 |
|---|---|
| Architecture standard | `0db3e07f58a9ba89c5b6a46925b179de265ee7e8` |
| Independent reference commit | `e9870a04b5ad03c575c1633406623854fa93b5de` |
| Linked assembly and caller commit | `1cf7c52df2b6b8d062015ab42d11fe2315a47a44` |
| Independent reference archive | `ea857544047e7f077850cfaca0cc7f88b3382cf85ed82fd15b08a65c261dbc1e` |
| ARM64 Expected archive | `a3c607606df645077e7f9637951c5d249357b6f602265a7c1c74b49b8bd23502` |
| x86-64 Expected archive | `5781995ecad1b00982ba8ad344a172557d53627e31ef271005426708ac3445ea` |
| RV64 Expected archive | `43ae487a76d04d38a8bc82d18ca12a2e015e79f4178a40977aae84cff55584c6` |
| ETHLIB snapshot supplying `Base.ByteOrder` | `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` |
| Seven-runner manifest | `ceaaad5b1bfb7658ee557aecd1c1cf7de94ed4e80d463587ecbe385b184b7d97` |
| Linked audit | `36c6d7dbeb1deea46b9db0d8f570d5d867ed646624ace2aba00ca4f27c8e33f4` |
| Independent runtime fixture | `b5e663f852755e737959f711c5ca1431ed1c800764ac820454fa118a0c03105c` |
| Seven linked bodies fixture log | `3d5928112e88768f8aa90b299e9b14dc152c0b38f0d72d57f0c8a1793a892a0b` |
| ARM64 fresh replay transcript | `5d91827ebe78a3951d686a29ac935b49448dd9c88288816fc65dee4962f594dc` |
| x86-64 fresh replay transcript | `c524c491fbd514a3d99f792401c99c0148384d3e6b470f0292c919ab61a5cdfb` |
| RV64 fresh replay transcript | `bfd87ff6a8378ba5e7dc9fc559c866c27b9e992d4de08efca3725ff996320407` |
| Seven-profile caller comparison transcript | `99bedbd0af609f30bff15a2fe0aee9abe576fc1d450487499c19b84115e20634` |
