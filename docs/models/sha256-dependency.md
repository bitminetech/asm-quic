# Scalar SHA-256 dependency

The QUIC build pins asm-crypto at `6df4597fa0c3584d5eef4f89cbc647797316853d`.
The scalar SHA-256 proofs come from asm-crypto revision
`8c7e8816e8c944af1466436bec37b45c7d4bf750`. Both revisions contain the same
Git blobs for the three `asm/core/<isa>/sha256.s` files.

| ISA | Git blob | Bytes including alignment, K and the initial state |
| --- | --- | ---: |
| x86_64 | `869db0f84f816dc8ee9e3347e845c3deaa0e4fed` | 1200 |
| arm64 | `35852c3b0d584360c30572088cb4105992e14c5d` | 896 |
| riscv64 | `2d6b26a3bd05bf7963f8ca76c9c6374ae51deddd` | 1344 |

The imported Lean modules are under `Models/AsmCrypto`, `Proofs/AsmCrypto`
and `Reference/AsmCrypto`. The [MIT license](../../lean/Models/AsmCrypto/LICENSE)
covers the asm-crypto source. The [EthLib subset](../../lean/Models/AsmCrypto/EthLib)
uses [CC0](../../lean/Models/AsmCrypto/EthLib/LICENSE). It comes from the
asm-crypto tree, which pins EthLib at `784bccaf1632af158cbe8fd7c056137cfd6c47b8`.
Its Lean namespace is `CryptoEth` so that QUIC can keep its existing EthLib pin.
[QuicTlsHashReference](../../lean/Proofs/QuicTlsHashReference.lean) proves
equality of the two byte interfaces by relating padding, round states,
the message schedule, block chaining and digest serialization.

The Lean 4.29.1 port uses local bounded case splits and explicit conditional
splits. Shared byte views use the repository's pinned Arm64 memory type.
The x86-64 decoder, execution observations and return check are separate from
the implementation proofs. The RISC-V scalar dispatcher checks the reduced
handler against Sail with kernel definitional equality, then selects the
existing [ordinary RAM interpretation](../../lean/Models/RISCV64Platform.lean)
of the platform hooks. The two Sail decode wrappers reduce directly to
`encdec_backwards` and `encdec_compressed_backwards`. The RISC-V control
flow proof checks consecutive sublists and recombines them with
`List.take_append_drop` to bound kernel memory usage.

The dependency entry points are `Crypto.X86_64.sha256.equal`,
`Crypto.ARM64.sha256.equal`, `Crypto.RISCV64.modeled_baseline` and
`Crypto.RISCV64.SailPort.native_first_return`. These theorems require
initial ABI, memory and placement facts from each caller. The [QUIC wrapper](../formal/quic-tls-hash.md)
establishes the caller facts and binds both symbol images. Its Linux RISC-V
proof uses the scalar execution and register lemmas with user-mode memory
handlers. The original machine-mode board profile remains separate.

## RISC-V RAM residency

The Linux caller supplies backing RAM for all bytes the invocation can read,
including writable stack slots. Their initial values may be arbitrary.
Sail's `readByte` raises `OutOfMemoryRange` on an absent byte. The byte
projection's default value does not grant permission to read a missing byte.

The [caller frame](../../lean/Models/QuicTlsHashRISCV64.lean) and
[nested SHA frame](../../lean/Expected/QuicTlsHashRISCV64Platform.lean)
both carry [RetainsRAM](../../lean/Models/RISCV64Resident.lean).
Each register step preserves memory. Each store inserts or replaces bytes
and preserves the presence of every previously mapped byte. The proofs
compose this property across calls, so the platform supplies access grants
only for states that preserve backing RAM and satisfy the frame conditions.
This applies to the TLS hash, message hash, reseed, random and peer ID proofs.
