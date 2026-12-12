# Configuration and state layout

`quic_layout` is an internal leaf with the core ABI `(config, extents, layout) → status`. The public entry points `quic_state_size` and `quic_init` give it independently known lengths for the 192-byte config prefix and the 32-byte result. The initialized state's layout keeps the same table and heap offsets.

## Evidence

- Requirements are pinned at asm-quic `c3ba146fb3891f5e8438655dad3038f0f37184d6` and [asm-standard `0db3e07f58a9ba89c5b6a46925b179de265ee7e8`](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md). The [reference](../../lean/Reference/QuicLayout.lean) was frozen at `e43cca1deb0689cac86d366e69e9d5e345fe0703`. The checked byte-order implementation comes from ETHLIB `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
- All seven profiles link assembly commit `5d213924a4d59d1dfb0d9754eec6a5b199b95c15`. The linked image receipt was generated with LLVM 23.1.5. It records two direct incoming call sites and no callees per profile. It records 368 leaf bytes for x86-64, 392 for ARM64 and 294 for RV64GC. The RV64GC fetch span includes two additional mapped padding bytes.
- The [assembly fixture](../../tests/verification/quic_layout_vectors.c) has SHA-256 `c083bd675e10888a2f70b46c7d4cb69f9656241f8da03c462d8872690372e7c6`. All 13,938 cases passed on Linux x86-64, Linux ARM64, Linux RV64GC and macOS ARM64. The remaining three profiles have linked artifact checks. The [Lean fixture](../../tests/runner/lean/QuicLayoutVectors.lean) passed the same set under Lean 4.29.1 using a fresh build of the ETHLIB byte-order source.
- The archived build receipt `trusted/artifacts-5d21392/runners.json` has SHA-256 `4b07040a9c634a71062f46200efd9e0cf5eab9a9fb7a938e678747fe4c7f3c57`. The linked-image and direct-call receipt `integration/quic-layout-linked-5d21392.json` has SHA-256 `193df4873030371ef02f20b0a085a1a4a64c3a3627c9975e9504b1f18d33d66e`.

## Proof status

- [Layout arithmetic](../../lean/Proofs/QuicLayoutArithmetic.lean) establishes that the machine-word table and heap calculations agree with the unbounded reference for valid sizes, and that the one-bit heap test agrees with the reference's natural-number calculation. The reference proves table containment, heap alignment and the total state's u64 bound.
- [ARM64 fetch](../../lean/Proofs/QuicLayoutARM64Fetch.lean) decodes the leaf's linked words under the imported ARM64 model and establishes determinism of a complete fetched invocation. [ARM64 extent failures](../../lean/Proofs/QuicLayoutARM64Short.lean) cover short output and config extents for every ARM64 profile with the corresponding status, unchanged memory and the declared continuation.
- [x86-64 fetch](../../lean/Proofs/QuicLayoutX86Fetch.lean) checks the linked decode partition and complete-call determinism. [x86-64 extent failures](../../lean/Proofs/QuicLayoutX86Short.lean) cover both short extents for all three x86-64 profiles with the corresponding status, unchanged memory and the declared continuation.
- [RV64GC fetch](../../lean/Proofs/QuicLayoutRVFetch.lean) checks the Sail fetch grants, decode, and complete-call determinism. [RV64GC short output](../../lean/Proofs/QuicLayoutRVShort.lean) establishes the status, unchanged memory and continuation on that path.
- [ARM64 successful suffix](../../lean/Proofs/QuicLayoutARM64Publish.lean) replays the 16 linked instructions from validated counts through the arithmetic, four result stores and first return. It proves the exact machine-word writes and success status.
- The `Baseline.Equal` statements are registered for seven profiles. The RV64GC short-config path, validation after the extent checks, x86-64 and RV64GC result publication, and complete execution and observation proofs remain open.
