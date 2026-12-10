# `quic_tls_hash` development boundary

The ARM64 development imports the unchanged `Sha256.hash32` definition from
[EthLib at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Cryptography/Hash/Sha256.lean).
The corresponding `Transcript.hash` definition uses `Sha256.hash32` on the
transcript bytes. The pinned Transcript source and SHA-256 source have the
respective SHA-256 digests `0aea4c4d5d860d8622235fe9d9155d993bf7ae28d892a9c87dd1e374130d8f64`
and `9507ce758cf7ec282c379032892b914c603b4c19c5cf61c2d5a299211684eaa4`.
EthLib's wider Transcript import closure requires Lean 4.36.0 and fails on this
repo's Lean 4.29.1 because `dite_eq_left` and `dite_eq_right` are unavailable;
the unchanged SHA-256 and Padding modules compile directly on 4.29.1.
No checked bridge imports the wider Transcript module.

The [ARM64 definitions](../../lean/Models/QuicTlsHashARM64.lean) record the
actual 4bb018a Linux development runner instruction words, the TLS layout and
an explicit contract for the baseline `crypto_sha256` symbol from asm-crypto
at `6df4597fa0c3584d5eef4f89cbc647797316853d`. The contract assumes that an
execution of the linked symbol on an aligned, bounded ByteList and disjoint
32-byte digest, with the stated stack and permissions, terminates at LR with
status zero and the EthLib digest. It permits writes only to the digest and the
callee's stack, preserves untouched memory cells, the modeled permissions,
callee-saved integer registers, the stack pointer and the modeled effect trace.
The target's code mapping and the interpretation of its execution relation are
additional assumptions. This is an assumed implementation guarantee, not a
proof of asm-crypto or a named OS boundary.

The [ARM64 scoped entry theorem](../../lean/Proofs/QuicTlsHashARM64EntryScoped.lean)
replays the actual prologue, relocated ADD/ADD/BL call and six pair loads plus
RET. It derives the crypto preconditions and continuation readiness from the
entry layout, composes the assumed callee transition, and establishes the
original return address and stack pointer, Running status, zero result,
transcript digest and unchanged memory cells outside the caller and callee
stack frames and digest. The proof uses a displacement parameter for the call.
Its axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

The [ARM64 caller theorem](../../lean/Proofs/QuicTlsHashARM64Equal.lean)
also establishes x19–x29 preservation. It connects the six pair stores to
indexed saved words, proves that the assumed SHA-256 callee preserves the
saved slots, and identifies the register values loaded by the fetched
epilogue. The theorem checks against the independently frozen
[ARM64 expected statement](../../lean/Expected/QuicTlsHashARM64.lean).
A fresh Lean 4.29.1 replay compiled all 32 proof modules in its dependency
closure and reported only `propext`, `Classical.choice` and `Quot.sound`.
The expected-only source archive and olean closure are externally frozen
with SHA-256 `45a4d31f3b50d9ba07ac87629af07e933ffd485013b7870499a9fe309ca14d33`
and `3d451805d4a6882f7e43d56d46d06ac0603c950f550a6efc18de73de11f82ccc`,
respectively. Section 8 trace, confidentiality, and target artifact binding
remain open.

The [Linux x86-64 caller theorem](../../lean/Proofs/QuicTlsHashX86_64Equal.lean)
follows the exact linked 48-byte caller from the 24ad020 development runner.
It composes ten fetched instructions, the assumed linked SHA-256 callee
transition, and eight fetched instructions. It establishes the original
transcript digest, zero status, the preserved registers, the return address
and stack pointer, and a bytewise memory frame. The x86-64 memory model is
total. The entry environment supplies ownership and access to the mapped
regions, including the callee's 504-byte stack frame. Fresh Lean 4.29.1
replay compiled the five proof modules against the independently frozen
[x86-64 expected statement](../../lean/Expected/QuicTlsHashX86_64.lean).
Its axiom audit reported `propext`, `Classical.choice` and `Quot.sound`.
The frozen source and olean archive SHA-256 digests are
`8def7d0bc9644942c3937129eea4c079e66e9bab7a4896bd7ea8edf42672f32e` and
`d324e9a776100e6f20db8c1c592f681f95d87309ca01708d518d14fe65573646`.
The macOS and Windows target profiles remain open.

The [Linux RISC-V caller theorem](../../lean/Proofs/QuicTlsHashRISCV64Equal.lean)
uses the fetched Linux RV64GC caller from the 24ad020 development runner.
The pinned Sail model fetches, decodes, and retires 17 instructions through
the relocated JAL and 15 instructions from the callee's continuation
through the final compressed return. The composed proof establishes the
original transcript digest, zero status, the original SP and return
PC, restoration of all 13 saved GPRs, and preservation of memory outside
the owned regions. The Linux boundary supplies ordinary RAM translation
and permissions for the caller's 112-byte frame and the callee's 480-byte
frame, code-fetch granules, and the transcript and digest. Fresh Lean 4.29.1
replay recompiled the nine caller proof modules and their three shared
RAM proof dependencies against the independently frozen
[RISC-V expected statement](../../lean/Expected/QuicTlsHashRISCV64.lean).
The axiom audit reported `propext`, `Classical.choice` and `Quot.sound`.
The frozen source and olean archive SHA-256 digests are
`e76cef5850e0ff86d8cc13769a001eaf16e88f17fc9d5940ae6c9bb12229e33b` and
`f7417338a0653155da69522305365eeff89e7d1c36d968d4f90a3bce9a7002d9`.

The Linux x86-64, ARM64 and RISC-V development runners at integrated QUIC
commit `3ec5674f9a431ab471f03ac2fd9af86fccaca2f6` passed the `handshake`
scenario under QEMU with digest `1afe81ea3fc84867`. LLVM disassembly of all
seven linked development runners shows the helper's direct call reaching the
linked crypto symbol. This inspection is not a complete static artifact,
relocation, loader or runtime binding check. The trusted runner manifest has
SHA-256 `da9cb96b12a988350c355222635a704803f204d47d071cbcccb20c960b5f499a`.
