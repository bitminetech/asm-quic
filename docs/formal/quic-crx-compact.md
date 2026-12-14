# CRYPTO receive compaction proof development

The independent reference validates CRYPTO receive intervals, shifts the unconsumed portion of the block forward in place, and updates the receive metadata. It uses the local packet number space and allocator layouts and the CRYPTO offset bound from RFC 9000. ETHLIB's TLS state machine delegates CRYPTO reassembly to the QUIC transport. The pinned ETHLIB source was checked for the transport operation. [Function contract](../reference/tls.md#function-quic_crx_compact) · [Lean reference](../../lean/Reference/QuicCrxCompact.lean) · [RFC 9000 §19.6](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.6)

The sole caller, `quic_tls_feed`, uses disjoint loans of 496 bytes for the packet number space and 4,080 bytes for the CRYPTO payload. The allocator header is outside the payload loan. After TLS returns, the caller reloads the payload's heap offset and skips the call when TLS discarded the space. Successful TLS consumption advances only within the first interval. The receive path bounds the block-relative end and the absolute end and merges touching intervals, so a valid live receive block has enough capacity for compaction. [State layout](../../include/state.inc) · [Receive constants](../../include/quic.inc)

The caller allocates 112 bytes on ARM64, 104 on x86-64 and 128 on RV64. The x86-64 caller additionally has its own incoming 8-byte return slot. Compaction now has zero allocated bytes on each ISA. The x86-64 invocation contributes an 8-byte return slot and the other ISAs use the link register. Each image has one call into compaction and no calls out.

## Proof status

The sealed Expected modules state the seven entry-to-return `Baseline.Equal` obligations with reference status and byte effects, ABI preservation, bounded safe accesses, and relational public traces. Public inputs exclude packet keys, payload and gap bytes, and inactive slots. RV64 ordinary RAM grants are tied to the guest footprint and checked against mapped reads, and its scalar control projection is restricted to the designated scratch registers and PC. [Common contract](../../lean/Expected/QuicCrxCompactBaseline.lean) · [ARM64](../../lean/Expected/QuicCrxCompactARM64.lean) · [x86-64](../../lean/Expected/QuicCrxCompactX86_64.lean) · [RV64](../../lean/Expected/QuicCrxCompactRISCV64.lean)

The Linux, macOS and Windows ARM64 entry-to-return theorems satisfy the full sealed `Baseline.Equal` statements. The clean replay verified each exact statement and found only `propext`, `Quot.sound` and `Classical.choice`. It also replayed the ARM64 proof through the fresh kernel checker. [ARM64 equivalence](../../lean/Proofs/QuicCrxCompactARM64Equal.lean)

The Linux, macOS and Windows x86-64 entry-to-return theorems satisfy the full sealed `Baseline.Equal` statements. The Linux RV64 proof establishes the same obligations from the mapped guest RAM through the return. It covers early rejection, scanning, copying overlapping payload bytes, shifting endpoints, retiring a fully consumed interval and preserving the remaining memory. Every execution prefix stays within 128 + 7 × the number of bytes moved. Equal public metadata fixes the complete trace. [RV64 equivalence](../../lean/Proofs/QuicCrxCompactRISCV64Equal.lean) · [RV64 memory result](../../lean/Proofs/QuicCrxCompactRISCV64Output.lean) · [RV64 public traces](../../lean/Proofs/QuicCrxCompactRISCV64Trace.lean) · [x86-64 equivalence](../../lean/Proofs/QuicCrxCompactX86Equal.lean) · [RV64 fetch](../../lean/Proofs/QuicCrxCompactRISCV64Fetch.lean) · [RV64 memory steps](../../lean/Proofs/QuicCrxCompactRISCV64Memory.lean)

The RV64 observer now computes the store access from Sail's address base `rs1` plus the decoded immediate and reports the original access width. An observer regression varies the stored data in `rs2` while holding the base fixed. The candidate-free RV64 observer correction has its own seal. The ARM64 and x86-64 modules retain the original seal. [RV64 observer](../../lean/Expected/QuicCrxCompactRISCV64.lean) · [Observer regression](../../lean/Proofs/QuicCrxCompactRISCV64Memory.lean)

## Evidence

| Input | Identity |
|---|---|
| Assembly source | `16382f3fdb45e09e252718fca6c0ca41e7324bf0` |
| Frozen reference source | `trusted/crx-compact-reference-b46e0e6/source.tar`, SHA-256 `75af53d8b4e304fff69e7828361feedbaba48a48f5426a5795202190b3f2f595` |
| Candidate-free Expected source | `trusted/crx-compact-expected-7c1737b/source.tar`, SHA-256 `6f2a5f359dc316c76a4b72fb92e90da88451827501e3b16928a50e4bf090d7ce` |
| ETHLIB read-only snapshot examined | `trusted/ethlib-c8ebfed`, revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` |
| Linked runner manifest | `trusted/artifacts-16382f3/runners.json`, SHA-256 `d16208fc86cd9d64d885cddde70dbda3f12d1cead101abea156fea7cda65ef7c` |
| Linked extraction and branch audit | `integration/quic-crx-compact-linked-16382f3.json`, SHA-256 `ea4180ce898b90f4662d49904a62bf1767cb27bbcecc01f73011043188fa3123` |
| Corrected RV64 expected sources | `trusted/crx-compact-rv-505e7d0/source.tar`, SHA-256 `1e6c76e0ef932b738afbb1e7c30934bf3d9586494d57f348d21ff2ebb504506c` |
| Seven-profile replay at `76f2f159` | `quic-crx-compact-agent/solo/complete7.log`, SHA-256 `489d3439a6016a2aad349df588aa92b1edd7e7881cf088832210330845420db2` |
| Fresh ARM64 equivalence replay | `quic-crx-compact-agent/arm64-replay.log`, SHA-256 `d8ae8d4fad723f13073b4b540564d558f840d2de2a9c3de1e7a465b9e9564584` |
| Focused linked-image runtime results | `integration/focused-images-16382f3/quic_crx_compact.log`, SHA-256 `e1ad7f6a830719c2605c0b4b190b0e4f2d801987c5ae4c3c16f2a0b10683654d` |

The reference and each isolated linked image passed 19,114 test cases covering valid reassembly and overlapping data, malformed interval metadata, and logical capacity shortage. The component replay rebuilds the sealed sources with Lean 4.29.1 and pinned ISA packages, checks the proof axioms, and verifies the linked instruction and caller bytes. [Reference vectors](../../tests/runner/lean/CrxCompactVectors.lean) · [Component replay](../../tests/verification/replay_crx_compact_components.sh)
