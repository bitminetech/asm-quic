# QUIC secp256k1 low-s normalization

The current RV64 registration checks the 196-byte body and the two read-only
32-byte tables at offsets 8074 and 8106. Both PC-relative address calculations
are rechecked against the linked runner. The sealed development evidence below
uses an earlier layout.

`quic_low_s` accepts the 32-byte big-endian signature scalar through a state pointer and returns an unsigned 64-bit status. On success the state contains the original scalar if it was at most half the curve order or the curve order minus the scalar otherwise. Zero and values at least the curve order fail with status 2 and preserve the state byte for byte. The immediate caller, `quic_host_verify`, takes its existing rejection path on nonzero status before calling `crypto_secp256k1_verify`.

## Reference

The reference in [QuicLowS.lean](../../lean/Reference/QuicLowS.lean) applies the low-s predicate and field negation from the ETHLIB signing step at revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The adapter checks the integer range before constructing the field element, so an out-of-range encoding never reaches modular reduction. [Signing](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Cryptography/Secp256k1/Sign.lean) · [Scalar field](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Cryptography/Secp256k1/Field.lean)

The ETHLIB dependency includes 26 source modules. Under Lean 4.29.1, the Montgomery arithmetic proof uses `dsimp only at hmul` before rewriting multiplication over addition, and replaces the newer conditional proof lemma names with `if_pos`, `if_neg`, `dif_pos`, and `dif_neg`. All other imported sources match the pinned ETHLIB snapshot byte for byte.

The independent adapter and requirements are frozen at asm-quic `3e54ca6565a853a93e72bc4f99dbc51245b0ba2e`. The [reference statement](../../lean/Expected/QuicLowSReference.lean) checks every natural-number encoding against the integer requirements. The [proof](../../lean/Proofs/QuicLowSReference.lean) proves its byte-vector corollary and that every accepted result is positive and low.

The [reference replay](../../tests/verification/replay_low_s_reference.sh) builds the sealed sources using Lean 4.29.1, checks the theorem's type and transitive axiom closure with `CheckScoped`, and runs `leanchecker --fresh`. The checked reference uses only `propext`, `Quot.sound`, and `Classical.choice`. Its 139,273 fixture cases passed. They cover nine scalar boundaries, every one-byte replacement at every position in those boundaries, and 65,536 pseudorandom scalars. [Lean vectors](../../tests/lean/QuicLowSVectors.lean) · [Assembly vectors](../../tests/vectors/quic_low_s.c)

## Linked assembly

The [linked image checker](../../tests/verification/check_low_s_linked.py) checked assembly commit `4339225db8abbf45b508bcafd3a1b9bc9ed3d1be` for Linux, macOS and Windows on x86-64 and ARM64, and for Linux on RV64. It checks the ELF, Mach-O or PE artifact digest and entry bytes, the instruction partition, two read-only RISC-V table addresses and their bytes, the single incoming direct call and its status check, and the absence of callees. The direct fixture passed on Linux x86-64, ARM64 and RV64 and on macOS ARM64. The remaining linked artifacts have static evidence.

The code image and modeled target statements are pinned at `57ed99488a625784d3338950e759075897d81725`. These statements require the shared `Quic.Baseline.Equal` predicate. The proof status of each profile is recorded only after its full instruction proof and kernel replay.

| Evidence | SHA-256 |
|---|---|
| `trusted/low-s-reference-3e54ca6/source.tar` | `07ce4373a03089e7005947426e3aa608a5adf7bd91e155a3f448e1d1d41ba351` |
| `trusted/low-s-all-57ed994/source.tar` | `4596ab54ae5c28065d14c000d10578577a4c5bf0ac8ec22876471c1725dab9a5` |
| `trusted/artifacts-4339225/runners.json` | `d8709fc76221b86a14eb98626a589d9d2b5483434bc152640ccb063210ae28a9` |
| `integration/quic-low-s-linked-4339225.json` | `e373217e9b521d59a7725248bd52515404e96e27b03d633228613352bbea8fc1` |


## ARM64 equivalence

The Linux, macOS, and Windows [ARM64 proofs](../../lean/Proofs/QuicLowSARM64.lean) establish the three equalities in [QuicLowSARM64Baseline.lean](../../lean/Expected/QuicLowSARM64Baseline.lean). The proof executes all selected instructions through the ARM64 fetch and step semantics and checks the result, access bounds, ABI and memory frames, unchanged state on failure, instruction bound, and exact public observations. The entry state allows every 32-byte encoding.

Run `tests/verification/replay_low_s_reference.sh EVIDENCE_ROOT LEAN_BIN arm64` to rebuild the sealed Expected closure, compare the exact theorem statements, run the fresh kernel replay, and compare the modeled image with the three linked ARM64 images. All three equalities passed with only `propext`, `Quot.sound`, and `Classical.choice`. The evidence under `quic-low-s-agent/checked-arm64-4339225` includes the scoped check log (SHA-256 `9657b88556508ef9b4659fd1383bf627c90e68627af8f647d5ca1cd81aa8e4cd`) and the image (SHA-256 `e81ac773a185885a1f394eee409009649b94af5df5337c2e566ecd35a3e97f80`).

## x86-64 equivalence

The Linux, macOS, and Windows [x86-64 proofs](../../lean/Proofs/QuicLowSX86_64.lean) establish the three equalities in [QuicLowSX86_64Baseline.lean](../../lean/Expected/QuicLowSX86_64Baseline.lean). The proof uses fetched x86 instructions and checks register and memory frames, access bounds, return behavior, rollback, the instruction bound, and exact public observations for every 32-byte encoding.

Run `tests/verification/replay_low_s_reference.sh EVIDENCE_ROOT LEAN_BIN x86_64` to rebuild the sealed Expected closure, compare the exact theorem statements, run the fresh kernel replay, and compare the modeled image with the three linked x86-64 images. All three equalities passed with only `propext`, `Quot.sound`, and `Classical.choice`. The evidence under `quic-low-s-agent/checked-x86_64-4339225` includes the scoped check log (SHA-256 `713a7d2b3e4dc5f01ceb4279ef14bd08a027e2cac0c91ccea8850033fb8271eb`) and image (SHA-256 `57d60068e5fd50b2b06ebb45903cd13d7f579d30d0da8edcd7071f7313de11dd`).

## RV64 equivalence

The Linux [RV64 proof](../../lean/Proofs/QuicLowSRISCV64.lean) establishes [LinuxExpected](../../lean/Expected/QuicLowSRISCV64Baseline.lean) by executing linked instruction bytes through Sail fetch, decode and retirement. The proof transports ordinary RAM grants across each preserved frame, follows both byte-comparison loops, and checks the descending subtraction and stores. It proves the reference result, failure rollback, ABI and memory frames, the instruction bound, and the exact public access trace for every 32-byte encoding.

Run `tests/verification/replay_low_s_reference.sh EVIDENCE_ROOT LEAN_BIN riscv64` to rebuild the sealed Expected closure, check the exact Linux theorem statement and transitive axiom closure, run fresh kernel replay, and compare the modeled code and two tables with the linked evidence.

The Linux RV64 equality passed with only `propext`, `Quot.sound`, and `Classical.choice`. The replay compared the 196-byte code body and the two 32-byte tables at entry offsets 7242 and 7274. The linked audit confirmed one immediate caller and zero callees on all seven profiles.

| Evidence under `quic-low-s-agent/checked-riscv64-4339225` | SHA-256 |
|---|---|
| `scope.log` | `b94a7c272d6370b4e3e924e1fb8a87e70c902b8e1b4531233b5b7ce76ca673f3` |
| `replay.log` | `649a17b52ef57e15f00aa15be5dfe8dfaab921c72339d1607d24367514e9dc36` |
| `linked.log` | `f3faeff334b89dde47b8ab25759274f06db781af5e7a92c49d83dbdf5a05ecd8` |
| `riscv64.bin` | `81295897cd3cd618873b653bf0b9710264a99084a76c2273a806b6d9fd49a037` |
| `riscv64-tables.bin` | `510a32e56ea9c45ee2ff2b320da553e214143bc10c0e259b836cb8b8523fe0fd` |
