# CRYPTO receive compaction proof development

The independent reference validates CRYPTO receive intervals, shifts the unconsumed portion of the block forward in place, and updates the receive metadata. It uses the local packet number space and allocator layouts and the CRYPTO offset bound from RFC 9000. ETHLIB's TLS state machine delegates CRYPTO reassembly to the QUIC transport. The pinned ETHLIB source was checked for the transport operation. [Function contract](../reference/tls.md#function-quic_crx_compact) · [Lean reference](../../lean/Reference/QuicCrxCompact.lean) · [RFC 9000 §19.6](https://www.rfc-editor.org/rfc/rfc9000.html#section-19.6)

The sole caller, `quic_tls_feed`, uses disjoint loans of 496 bytes for the packet number space and 4,080 bytes for the CRYPTO payload. The allocator header is outside the payload loan. After TLS returns, the caller reloads the payload's heap offset and skips the call when TLS discarded the space. Successful TLS consumption advances only within the first interval. The receive path bounds the block-relative end and the absolute end and merges touching intervals, so a valid live receive block has enough capacity for compaction. [State layout](../../include/state.inc) · [Receive constants](../../include/quic.inc)

The caller allocates 112 bytes on ARM64, 104 on x86-64 and 128 on RV64. The x86-64 caller additionally has its own incoming 8-byte return slot. Compaction now has zero allocated bytes on each ISA. The x86-64 invocation contributes an 8-byte return slot and the other ISAs use the link register. Each image has one call into compaction and no calls out.

## Proof status

The sealed Expected modules state the seven entry-to-return `Baseline.Equal` obligations with reference status and byte effects, ABI preservation, bounded safe accesses, and relational public traces. Public inputs exclude packet keys, payload and gap bytes, and inactive slots. RV64 ordinary RAM grants are tied to the guest footprint and checked against mapped reads, and its scalar control projection is restricted to the designated scratch registers and PC. [Common contract](../../lean/Expected/QuicCrxCompactBaseline.lean) · [ARM64](../../lean/Expected/QuicCrxCompactARM64.lean) · [x86-64](../../lean/Expected/QuicCrxCompactX86_64.lean) · [RV64](../../lean/Expected/QuicCrxCompactRISCV64.lean)

The ARM64 components prove the complete excessive-count rejection path, the base and consumed-count publication, the overlapping forward copy, and the three status return sequences from live fetched instructions. The ARM64 entry header read and final validation branches also have fetched proofs. Range shifting and first-range retirement have checked per-iteration fetched steps. The copy proof gives the exact byte transformation, read and write addresses, and preserved permissions and register frame for that loop. The x86-64 and RV64 components prove linked-image fetch and decode facts over their pinned ISA semantics. The seven full entry-to-return theorems are pending. [ARM64 header](../../lean/Proofs/QuicCrxCompactARM64ValidateHead.lean) · [ARM64 final validation](../../lean/Proofs/QuicCrxCompactARM64ValidateTail.lean) · [ARM64 reject](../../lean/Proofs/QuicCrxCompactARM64Count.lean) · [ARM64 publication](../../lean/Proofs/QuicCrxCompactARM64Publish.lean) · [ARM64 copy](../../lean/Proofs/QuicCrxCompactARM64Copy.lean) · [ARM64 ranges](../../lean/Proofs/QuicCrxCompactARM64Ranges.lean) · [ARM64 retirement](../../lean/Proofs/QuicCrxCompactARM64Retire.lean) · [ARM64 return](../../lean/Proofs/QuicCrxCompactARM64Return.lean) · [x86-64 fetch](../../lean/Proofs/QuicCrxCompactX86Fetch.lean) · [RV64 fetch](../../lean/Proofs/QuicCrxCompactRISCV64Fetch.lean)

## Evidence

| Input | Identity |
|---|---|
| Assembly source | `16382f3fdb45e09e252718fca6c0ca41e7324bf0` |
| Frozen reference source | `trusted/crx-compact-reference-b46e0e6/source.tar`, SHA-256 `75af53d8b4e304fff69e7828361feedbaba48a48f5426a5795202190b3f2f595` |
| Candidate-free Expected source | `trusted/crx-compact-expected-7c1737b/source.tar`, SHA-256 `6f2a5f359dc316c76a4b72fb92e90da88451827501e3b16928a50e4bf090d7ce` |
| ETHLIB read-only snapshot examined | `trusted/ethlib-c8ebfed`, revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` |
| Linked runner manifest | `trusted/artifacts-16382f3/runners.json`, SHA-256 `d16208fc86cd9d64d885cddde70dbda3f12d1cead101abea156fea7cda65ef7c` |
| Linked extraction and branch audit | `integration/quic-crx-compact-linked-16382f3.json`, SHA-256 `ea4180ce898b90f4662d49904a62bf1767cb27bbcecc01f73011043188fa3123` |
| Fresh component replay through assembly publication and return | `quic-crx-compact-agent/replay-0dc066c.log`, SHA-256 `2321e0e2c71579f1d5a2453ea9f1c32bdea6a23e6c444ed7a96a9d27cf5f5e54` |
| Focused linked-image runtime results | `integration/focused-images-16382f3/quic_crx_compact.log`, SHA-256 `e1ad7f6a830719c2605c0b4b190b0e4f2d801987c5ae4c3c16f2a0b10683654d` |

The reference and each isolated linked image passed 19,114 test cases covering valid reassembly and overlapping data, malformed interval metadata, and logical capacity shortage. The component replay rebuilds the sealed sources with Lean 4.29.1 and pinned ISA packages, checks the proof axioms, and verifies the linked instruction and caller bytes. [Reference vectors](../../tests/runner/lean/CrxCompactVectors.lean) · [Component replay](../../tests/verification/replay_crx_compact_components.sh)
