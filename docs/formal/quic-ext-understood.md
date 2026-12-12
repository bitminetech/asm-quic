# Formal verification of quic_ext_understood

The core ABI passes pointers to the DER OID content, an aligned little-endian
u64 byte count, and an aligned little-endian u64 result. The predicate
returns `QUIC_OK` and writes one flag. The flag is 1 exactly for
2.5.29.{14,15,17,19,35,37}. The scanner handles the libp2p extension itself.
[Certificate ABI and policy](../reference/certificates.md#function-quic_ext_understood)

The local reference implements the six-OID policy from the certificate
documentation at `89462ed7ed5d4d2bf10c235847f53cfa0485e811`. ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` permits only the libp2p
OID as a critical extension. The local policy adds six OIDs to that
rule, with ETHLIB as the reference for the surrounding certificate
behavior. [Local reference](../../lean/Reference/QuicExtUnderstood.lean)
[Independent statement](../../lean/Expected/QuicExtUnderstoodReference.lean)
[Reference proofs](../../lean/Proofs/QuicExtUnderstoodReference.lean)
[Pinned ETHLIB policy](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Libp2p/Tls.lean#L446-L461)

| ISA | Profiles | Expected statement | Proof | Symbol bytes |
| --- | --- | --- | --- | --- |
| ARM64 | Linux, macOS, Windows | [Baseline](../../lean/Expected/QuicExtUnderstoodARM64Baseline.lean) | [Equal](../../lean/Proofs/QuicExtUnderstoodARM64.lean) | 100 |
| x86-64 | Linux, macOS, Windows | [Baseline](../../lean/Expected/QuicExtUnderstoodX86_64Baseline.lean) | [Equal](../../lean/Proofs/QuicExtUnderstoodX86_64.lean) | 63 |
| RV64GC | Linux | [Baseline](../../lean/Expected/QuicExtUnderstoodRISCV64Baseline.lean) | [Equal](../../lean/Proofs/QuicExtUnderstoodRISCV64.lean) | 74 plus 2 fetch bytes |

The proofs use fetched ISA execution and establish return status, result
word, frame, input preservation, read and write footprints, bounded
termination and exact public traces. They cover every u64 extent and
every byte alignment of the OID. When the extent is 3, short-circuit
branches read one to three bytes. The extent and OID bytes are public
certificate data. x86-64 reads the stack return word. ARM64 and RV64
return through their link registers. The last RV64 fetch requires two
padding bytes beyond the function symbol because the aligned return
fetch uses a four-byte granule.

## Linked artifacts and replay

The source built for the linked runners was
`f967530b8d69a13bec49aa800aadd2ed3ff64088`. The audit checks artifact
hashes, executable mappings, overlapping relocations, the exact leaf
image and branch targets, and the sole caller `quic_cert_exts` on each
profile. It checks the caller's instructions around the three ABI
arguments, direct call and continuation. Each sealed model's entry and call addresses
match the linked receipt. The leaf has zero callees and
does not perform OS calls.

| Artifact relative to the evidence root | SHA-256 |
| --- | --- |
| `trusted/artifacts-f967530/runners.json` | `84973d8ee483812cb74419990419192ba3c465d430ddfcb04ea62f2d397f1076` |
| `integration/quic-ext-understood-linked-f967530.json` | `7d43c7eeed3cf4513a415dc709cd0094399f7d1b6b375d75f4ae1a506917a10d` |
| `quic-ext-understood-agent/linked-audit.log` | `437cd01bb28a104c1e736c3023806b47661b8ad77d3c0501df657b19b78a5d6c` |
| `quic-ext-understood-agent/binding-audit.log` | `c682a43ab02b1b170269212c271a6d6f1c675dc9b7d9152e65cec9cc39af5ef9` |
| `trusted/ext-understood-reference-a8b771f/source.tar` | `1be280f200839b293faf1b642b3602124ef58746051faedd9fd068535e50b268` |
| `trusted/ext-understood-arm64-4ea2588/source.tar` | `b0c0cd2c436a304c80b3a3036398f1f3868833ac008b2dfa9c56fadd05e98898` |
| `trusted/ext-understood-x86_64-4ea2588/source.tar` | `9a39c7c1c47c40b267e834107a491615dc4580590eb66e231500e9737f7286d8` |
| `trusted/ext-understood-riscv64-4ea2588/source.tar` | `a288c1bffa3b2e11b493185b19226902213b5754d1d4439822c618b00f48fda5` |

The scoped replay rebuilds each sealed source closure independently,
checks the expected object hashes after the candidate build and then runs
`CheckScoped`, `leanchecker --fresh` and exact linked-image comparisons.
The pinned ISA inputs use ARM64 `f237434`, x86-64 `3a1ce9d` and RV64GC
`4d891dd` with Lean 4.29.1. The theorem axiom closures are limited to
`propext`, `Quot.sound` and `Classical.choice`.

```sh
python3 -B -E tests/verification/check_ext_understood_linked.py "$evidence_root" "$llvm_objdump"
for isa in arm64 x86_64 riscv64; do
  bash tests/verification/replay_ext_understood_scoped.sh "$isa" "$evidence_root" "$lean_bin"
done
```

| Scoped log under `quic-ext-understood-agent/` | SHA-256 |
| --- | --- |
| `scoped-arm64.log` | `230acc8be6c7906b4382c1f545330565c8f3b09b02c753a77531d7d4ef27733f` |
| `scoped-x86_64.log` | `d1a13ab3528d020c55af6589abb50a51f26dd6133a38d9568ecd85fa5b1fb19a` |
| `scoped-riscv64.log` | `90f0d0b2fb081db059c7ff3f99ec59e8fafe9dfd36223470019f3164b3003073` |

## Runtime vectors

All three Linux profiles and macOS ARM64 passed 16,777,216 three-byte
values and 17 length cases. The fixture checks status, input
preservation and output canaries across eight input offsets. macOS
ARM64 also passed 257 read-only guard-page cases. The Lean reference
passed 256 suffix values, six wrong-prefix cases and 17 lengths. The
`fixture_correspondence` theorem equates the reference with the C
fixture's numeric oracle for every three-byte value.
[C fixture](../../tests/runner/ext_understood_vectors.c)
[Lean vectors](../../tests/runner/lean/QuicExtUnderstoodVectors.lean)
[Oracle correspondence](../../lean/Proofs/QuicExtUnderstoodReference.lean)

| Focused log under `quic-ext-understood-agent/focused-f967530/` | SHA-256 |
| --- | --- |
| `linux-arm64.log` | `b75c9876632ab04efae5667b46c958c797e368b41232e91785145a53d2b749ea` |
| `linux-riscv64.log` | `71f93e2a10a24b90a1ed6eb4fc8eb8c3f7858eee69b3e655ae51ab0458e8c455` |
| `linux-x86_64.log` | `5b2b578c11691537a46c6d70347ef5e73ddfada90e3f44ff9e3571b648d5a47a` |
| `macos-arm64.log` | `cf3f5567b0ad3920e93de52d4a891928273459c7602950ec52439fca3da324d0` |
