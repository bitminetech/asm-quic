# `quic_cc_lost` development evidence

The [Lean reference](../../lean/Reference/QuicCCLost.lean) implements the
[recovery transition](../reference/recovery.md#function-quic_cc_lost).
The unsigned recovery-epoch comparison determines whether the state changes.
For a new epoch, the threshold is half the old window, rounded down, and the
new window is floored at two 1200-byte datagrams.
[RFC 9002 §7.3.2 and Appendix B.6](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.3.2)

The scoped statements cover the exact fetched instruction and data-address
trace, reference memory updates, and the ABI frame, status and return.
The trace may depend on the recovery-epoch test and the minimum-window test.
There are no data accesses for `now` when the sent timestamp is at or before
the start of the current epoch.

The calling environment supplies executable leaf bytes, running ISA state, a
valid return path and aligned accessible extents with the separation in the
recovery requirements. The Linux RISC-V model assumes stable user mappings
in ordinary RAM and excludes physical aliases between the modified fields
and the protected code, data and translation footprints. Sail may fetch two
arbitrary trailing bytes along with the final compressed return. The model
uses the pinned Sail fetch and decoders and the restricted instruction handlers,
including the base-instruction expansions for the compressed encodings.
Correspondence with the full dispatcher remains a separate gate.

## Frozen replay

All three candidates passed independent statement and origin checks under
Lean 4.29.1. Each axiom closure is `propext`, `Quot.sound` and
`Classical.choice`.

| ISA | Theorem | Replay log SHA-256 |
| --- | --- | --- |
| ARM64 | `Quic.CCLost.ARM64.quic_cc_lost.equal` | `f196af564c6aa24186a8893c5a1dc0f7eae7bfc42cfae68f59e4b784f352a3df` |
| x86-64 | `Quic.CCLost.X86_64.quic_cc_lost.equal` | `ef2e79ec0594e691c05c5f836d0c1c3a5cffbd5e98d497e3a2750efe230a2786` |
| RISC-V | `Quic.CCLost.RISCV64.quic_cc_lost.equal` | `5baf7c16bd649afc87e332c78aea439eaa18d0da150655bf65f886951fb70de8` |

The ISA inputs are the Arm64 model at
`b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, X86Lean at
`2a32a6ec0b5ddfe625f3720ac647082830390917` and the RV64GC Sail import at
`51c635c460125ac87955d061fcd902ce03b8011f` with Lean Sail at
`079463134b9c50450b8393e1566a09fc492a34d9`.

| Targets | Expected-only olean archive SHA-256 |
| --- | --- |
| ARM64 and x86-64 | `ac020051a0f43b3197fb4515a4c89e62e3020a38150425a9d7e3de43e34c60e7` |
| RISC-V | `a80d1b658670cf4b34a052be0da3a2dc56dc04bc85750649684f58a108444457` |

## Built images

The seven scoped linked-symbol checks passed for builds of
`31357f25b67497c373bf9dfb08435b72a4699b7f`. The frozen model images match the
independently extracted Linux symbol images byte for byte. The linked checker
uses ELF, PE and Mach-O symbol and relocation metadata. For Mach-O it also
uses the pinned symbol length and LLVM dyld-table decoding.

| ISA | Linked runner profiles | Bytes | Image SHA-256 |
| --- | --- | ---: | --- |
| x86-64 | Linux, macOS, Windows | 62 | `3e8681add333ee83a488cbb38107539b8e218da2f7b084a8f14223459b27d263` |
| ARM64 | Linux, macOS, Windows | 64 | `cec947a3d7060a975a0844278149f4cbb489cb9e0e43fb9659ba9407c43a532a` |
| RISC-V | Linux | 50 | `e357ee61b7321f302e2a996f19b269e142627d4d21eee1730180a152bd323d1a` |

The artifact manifest SHA-256 is
`87d80d08e0e52510bf3f55fbb3866b85c6d10ce05d5d03e095036a782474ded3`.
The seven-check log SHA-256 is
`fc11e7a6b7daceef3a32a7a9390dfb68cf723bbbeee04c0ada5dedea75d10804`.

The integrated vectors and scenarios passed on all three Linux architectures.
The focused ABI harness checked no-op boundaries, unsigned high-bit timestamps,
odd and maximum windows, the 2400-byte floor, input preservation and guards
around the state buffer. Linux x86-64 ran natively. Linux ARM64 and RISC-V
ran under QEMU.

Section 8 checked status requires official CI statement, kernel and artifact
checks, runtime loader and binding evidence and checked dispatcher and caller
paths.
