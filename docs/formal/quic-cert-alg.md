# Certificate signature AlgorithmIdentifier verification

The registered reference imports the pinned ETHLIB `readAlgorithm` parser
and its DER reader from the [TLS](../../lean/Imports/ethlib/EthLib/Networking/Libp2p/TlsAlgorithm.lean)
and [DER](../../lean/Imports/ethlib/EthLib/Serialization/DerValues.lean) extractions.
The [lock](../../lean/Imports/ethlib.lock.json) records the revision, original
source hashes, extracted hashes and declarations.

The [L0 contract](../reference/certificates.md#function-quic_cert_alg) classifies the full DER content of a signature AlgorithmIdentifier. It accepts ecdsa-with-SHA256 and Ed25519 with absent parameters. The [independent requirements](../../lean/Requirements/QuicCertAlg.lean) specify the exact canonical content. The [reference theorem](../../lean/Proofs/QuicCertAlgReference.lean) equates the pinned ETHLIB parser and OID-based reference with those requirements for all byte lists. [RFC 8410 §6](https://www.rfc-editor.org/rfc/rfc8410#section-6) specifies the Ed25519 AlgorithmIdentifier. [RFC 5758 §3.2](https://www.rfc-editor.org/rfc/rfc5758#section-3.2) specifies the ecdsa-with-SHA256 parameter rule.

| ISA | Profiles | Expected statements | Candidate proofs |
|---|---|---|---|
| x86-64 | Linux, macOS, Windows | [Expected](../../lean/Expected/QuicCertAlgX86_64Baseline.lean) | [Equal](../../lean/Proofs/QuicCertAlgX86_64.lean) |
| ARM64 | Linux, macOS, Windows | [Expected](../../lean/Expected/QuicCertAlgARM64Baseline.lean) | [Equal](../../lean/Proofs/QuicCertAlgARM64.lean) |
| RV64 | Linux | [Expected](../../lean/Expected/QuicCertAlgRISCV64Baseline.lean) | [Equal](../../lean/Proofs/QuicCertAlgRISCV64.lean) |

The proofs start at the ABI entry with aligned buffers, a live guest, the independently loaded byte image, disjoint writable output, and readable declared inputs. They derive instruction fetch, decoding, complete execution to the linked return, exact bounded data accesses, output equality, and stack contents and non-output memory preservation. The RV64 model uses Sail decode and scalar semantics with guest-anchored mapped instruction and data reads. The trace is determined by the public pointers, extent, and certificate bytes. Output pre-state and unrelated machine data are absent from the observation. The one `quic_cert_check` call site stages content at a known-aligned location. The classifier body contains no outgoing calls. The caller's certificate parser and staging loop are outside the leaf theorem.

## Replay

Run [replay_cert_alg_scoped.sh](../../tests/verification/replay_cert_alg_scoped.sh) with the evidence root, the Lean 4.29.1 `bin` directory, and one of `x86_64`, `arm64` or `riscv64`. The script verifies the independent seals, rebuilds the expected sources before adding candidate proofs, checks the exact expected statements and their axiom dependencies, and runs `leanchecker --fresh` and the 3,880 Lean reference vectors. It checks the model bytes and call-site bytes against each sealed runner, then compares the decoded direct call target and call site with the values in the expected Lean closure.

| Evidence | Source |
|---|---|
| Reference inputs | `trusted/cert-alg-reference-04f76a6/source.tar` |
| Candidate-free expected closure | `trusted/cert-alg-expected-b61e26d/source.tar` |
| Pinned ETHLIB source closure | `trusted/cert-alg-ethlib-c8ebfed/source.tar` |
| Linked image and call-site receipt | `integration/quic-cert-alg-linked-baad264.json` |
| Linked binaries and runner manifest | `trusted/quic-cert-alg-images-baad264/` and `trusted/artifacts-baad264/runners.json` |
| Isolated linked-body vectors | `integration/focused-images-baad264/quic_cert_alg.log` (3,880 per profile) |
| Extended linked-body vectors | `integration/extended-images-baad264/quic_cert_alg_extended.log` (195,232 per profile) |

ETHLIB is pinned at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The replay builds the secp256k1 Montgomery proof from a separate temporary compatibility copy whose digest matches the established low-s variant. The proof edits use four renamed `ite`/`dite` lemmas and unfold a local hypothesis before rewriting it. The extracted snapshot remains unchanged and the parser is built from the exact pinned source. Linked evidence is from assembly commit `baad264e2e3f1c6edea77b7fb1c3d5f4c5f6aabd`.
