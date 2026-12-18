# Formal verification of quic_ext_understood

The core ABI passes three eight-byte-aligned buffer pointers to the DER OID
content, a little-endian u64 byte count, and a little-endian u64 result. The predicate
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
termination and exact public traces. They cover all u64 extents with accessible, nonwrapping buffers and
eight-byte-aligned bases. When the extent is 3, short-circuit
branches read one to three bytes. The extent and OID bytes are public
certificate data. x86-64 reads the stack return word. ARM64 and RV64
return through their link registers. The last RV64 fetch requires two
padding bytes beyond the function symbol because the aligned return
fetch uses a four-byte granule.

The sole production caller, `quic_cert_exts`, gets the OID content start
and end from a successful DER parse bounded by the enclosing Extension.
It checks their unsigned order and requires a three-byte difference
before reading the contents. Only three-byte OIDs can match the six-OID
policy. For that case the caller reads three individual bytes from the
wire cursor and copies them into an aligned slot in its existing frame.
Separate aligned frame slots hold the byte count and outcome. The current
caller branches to rejection on a nonzero status before loading the flag.

## Linked artifacts and replay

The linked runners use source commit
`4250719ade72c15b4b3b8d4218e14d74ea63dbff`. Commit
`bf88a07d00c85e51115c7e2598919b3b6e605c16` pins the revised entry
geometry and linked addresses in the candidate-free expected closures. The audit checks artifact
hashes, executable mappings, overlapping relocations, the exact leaf
image and branch targets, and the sole caller `quic_cert_exts` on each
profile. It checks the 32 instructions preceding the direct call and the
first instruction after it. Each sealed model's entry and call addresses
match the linked receipt. The leaf has zero callees and
does not perform OS calls.

| Artifact relative to the evidence root | SHA-256 |
| --- | --- |
| `trusted/artifacts-4250719/runners.json` | `557805edccfec6bdbf05a29d80d4f7b5bb5b028813339f27903d73ba0c9a3bd4` |
| `integration/quic-ext-understood-linked-4250719.json` | `a8703251f5c2a5bcb1c4f11f336e8b5d98f40d66b2adb1c1c7f9bb1013157589` |
| `integration/quic-ext-understood-staging-linked-4250719.json` | `b1b7b18b1cf0c4a180429e7c9c6879fa479e5ab0822d15317aacdafd4bdb0167` |
| `quic-ext-understood-aligned-agent/linked-audit.log` | `3eff88e95d82da1feba0eb6c9e53edb6529fb29d6c9bbb859f9d7971113665b2` |
| `trusted/ext-understood-reference-a8b771f/source.tar` | `1be280f200839b293faf1b642b3602124ef58746051faedd9fd068535e50b268` |
| `trusted/ext-understood-aligned-arm64-bf88a07/source.tar` | `eba42b513e3adcb1aa93b384930db8585d110c90ff536797be94dbba6e7ffd03` |
| `trusted/ext-understood-aligned-x86_64-bf88a07/source.tar` | `ea79a7225f3b3eeb84725f81b1b732de0053d6f14a0897bd71099fa1774efd56` |
| `trusted/ext-understood-aligned-riscv64-bf88a07/source.tar` | `ee9dcb2d0b86a67cecdb750d8c06cbbb6af94db657b3feb81ee9948227c7d7f6` |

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

| Scoped log under `quic-ext-understood-aligned-agent/` | SHA-256 |
| --- | --- |
| `scoped-arm64.log` | `6370aae25585df789f226bbe220db17a192da8f2276a5bf950fc7b66cd74f8fc` |
| `scoped-x86_64.log` | `8c17b27b3580f0ccd60d205e6db76111dd62a6f0eb45dd4dcdb37d2b805ff528` |
| `scoped-riscv64.log` | `9310e70e406872adace916cf477fb58621a8003f380c3a96edb5caa98636a4e8` |

## Runtime vectors

The aligned fixture passes all 16,777,216 three-byte values and 17
length cases using the exact leaf bytes from each of the seven linked
profiles. It checks status, input preservation and output canaries. On
macOS the fixture also includes read-only guard-page cases using an
aligned staging address. The Lean reference passes 256 suffix values,
six wrong-prefix cases and 17 lengths. The `fixture_correspondence`
theorem equates the reference with the C fixture's numeric oracle for
every three-byte value.
[C fixture](../../tests/runner/ext_understood_vectors.c)
[Lean vectors](../../tests/runner/lean/QuicExtUnderstoodVectors.lean)
[Oracle correspondence](../../lean/Proofs/QuicExtUnderstoodReference.lean)

The focused result is recorded at
`integration/focused-images-4250719/quic_ext_understood.log`
(SHA-256 `5b2511c47650fa62438229d53c951899bc5c752dd15237a14b389aa047fffa8d`).
