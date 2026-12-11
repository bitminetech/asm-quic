# `quic_crx_touches` verification

The [function contract](../reference/packets.md#function-quic_crx_touches), [Lean reference](../../lean/Reference/QuicCrxTouches.lean), and [byte layout](../../lean/Expected/QuicCrxTouches.lean) describe the internal inclusive interval query. The implementation is assembly commit `ee68f4cef8ae7990cca27ed71646afed0ee9474f`. The baseline follows ARCHITECTURE.md at `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`.

| ISA and OS profiles | Independent `equal` statement | Proof | Code bytes | Instruction bound |
| --- | --- | --- | ---: | ---: |
| ARM64 on Linux, Windows and macOS | [Expected](../../lean/Expected/QuicCrxTouchesARM64Equal.lean) | [Proof](../../lean/Proofs/QuicCrxTouchesARM64Equal.lean) | 56 | 46 |
| x86-64 on Linux, Windows and macOS | [Expected](../../lean/Expected/QuicCrxTouchesX86Equal.lean) | [Proof](../../lean/Proofs/QuicCrxTouchesX86Equal.lean) | 48 | 53 |
| RV64GC on Linux | [Expected](../../lean/Expected/QuicCrxTouchesRISCV64Equal.lean) | [Proof](../../lean/Proofs/QuicCrxTouchesRISCV64Equal.lean) | 40 | 48 |

Each registered theorem proves the shared `Quic.Baseline.Equal` requirements for the linked helper and its return to the sole direct caller. The proofs establish workload bounds for every admitted execution prefix, byte-for-byte output and frame, status zero, ABI preservation, and the absence of external effects. The confidentiality proof compares fetched instruction and data-access traces when the public addresses, return context, query endpoints, count, and active received endpoints agree. Inactive pairs and prior output bytes are arbitrary. The timing model charges for retirement and architectural fetches, reads and writes at a fixed public machine history. x86-64 observes the read of the return stack slot. RV64GC observes Sail's four-byte fetch at aligned addresses, including when the decoded instruction is compressed.

`quic_on_crypto` supplies the pointers, extents, alignment, count invariant and normal continuation described in the function contract. The loader supplies the stable executable image and its approved slide. The invocation loans hold for the entire call, including against callbacks and concurrent accesses. Linux RV64GC uses ordinary readable RAM with stable translation, enabled compressed decoding, disabled landing-pad enforcement for the return, and a coherent physical output projection disjoint from other live bytes.

## Development replay

Lean 4.29.1 rebuilt the independent statement closure and the candidate proof modules at proof revision `30a1d5b803611f0a117bcb2d507c3ae8d2b35447`. [CheckScoped](../../tests/runner/lean/CheckScoped.lean) confirmed all seven declaration providers and expected types at trust zero. The combined audit also checked exact registered types and byte identity against the seven linked images, and passed `leanchecker --fresh EqualAudit`. Each transitive axiom set is `propext`, `Classical.choice` and `Quot.sound`. The linked edge check independently compared the expected entry, call displacement, call bytes and continuation bytes for all seven profiles.

| Server artifact | SHA-256 |
| --- | --- |
| `trusted/crx-touches-reference-bdfacba/source.tar` | `98e07006784b859a809e681e782197df5039cd8bf47f173d88328707b57b9718` |
| `trusted/crx-touches-equal-1cb50ad/source.tar` | `23779d5429b2deb2c2a808969682041b17ef2eb853e8d42b20199578e00520dd` |
| `trusted/artifacts-ee68f4c/runners.json` | `e49d6f189009ed875746e5f904dfd118444404e547c46259125a501455613bab` |
| `integration/quic-crx-touches-linked-ee68f4c.json` | `52fb204588306b1afd54d6bdfb09d7778cc6ff9283689b2c2cc9d4393302b0aa` |
| `quic-crx-touches-agent/audit-30a1d5b8/linked-edges.log` | `6b2f5dbf7e24850aca01ea245b6bca57179eab78b3080cc416be5fdd30af78ef` |
| `quic-crx-touches-agent/audit-30a1d5b8/receipt.log` | `54815988f8140fce70decd3c42a2e51b36a5c4ff427df24c7cd0055a1c2c27db` |

The individual type and axiom receipts are the seven `statement-*.log` files in the audit directory. The ISA sources are x86lean `2a32a6ec0b5ddfe625f3720ac647082830390917`, ARM64 `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, and sail-riscv-lean `51c635c460125ac87955d061fcd902ce03b8011f` with lean-sail `079463134b9c50450b8393e1566a09fc492a34d9`. Official CI registration and generated matrix ticks are pending.

## Section 3 vectors

All 11,220 focused interval cases matched the frozen Lean reference on the Linux proof host. They include both exact-adjacency boundaries, an empty set, four active pairs, gaps, overlaps and unsigned endpoint extremes. Linux x86-64, Linux ARM64, Linux RV64GC and native macOS ARM64 each passed the focused grid and the full runner and loop. The linked-byte and proof checks cover Windows ARM64, Windows x86-64 and macOS x86-64.

| Artifact under `quic-crx-touches-agent/focused-ee68f4c/` | SHA-256 |
| --- | --- |
| `vectors.c` | `8fd99dcd42235c11ad799f6bb49f2552542d5cdb93b2af4f26528748e596a195` |
| `reference.lean` | `df25dc02e504919bd778f910d2094bcf6e49df9d58e7ceb70402f2a145021d26` |
| `reference.log` | `64043b4b6ec897374dd90cf2d3091af0edc04857250abaa25699352329576f98` |
| `linux-arm64.log` | `d03efa695112adb885edb316b1659b66b9a78873f43087675d926f7f487f0d0f` |
| `linux-riscv64.log` | `ea831b53304d5fc867c2bf4ee1e7677f1c2b19927858a27e238fe5c103ee2d8d` |
| `linux-x86_64.log` | `d456954fae2af959d8b6068117494756e5d10643cb53e565e22479f7cb3191ff` |
| `macos-arm64.log` | `ba5e7e7f8aab5bd91f9f0deb205e2227fb22f76ae7556f6ba309a73e3904bf5e` |
