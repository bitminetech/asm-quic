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

The [linked caller theorem](../../lean/Proofs/QuicTlsHashLinkedProfiles.lean)
instantiates the conditional architectural result for Linux, macOS and
Windows on ARM64 and x86-64 and for Linux on RISC-V. The seven development
runner artifacts are pinned by the external manifest for integrated commit
`31357f2` with SHA-256
`87d80d08e0e52510bf3f55fbb3866b85c6d10ce05d5d03e095036a782474ded3`.
Disassembly verified that every platform-specific caller body agrees with
its ISA's earlier runner through the return except for the direct call
relocation. The theorem derives each call target from its encoded
displacement, with a uniform load slide, and uses the conditional
implementation contract at that exact target. The independent
[expected statement](../../lean/Expected/QuicTlsHashLinkedProfiles.lean)
was frozen with source SHA-256
`b71ebb12ea49a124df5305d532bd3cac0071883b8ab836c41c62698ca0741aae` and
olean archive SHA-256
`88a44b360ac960e791c3221511ed2d557f9a39a705860aeea93cacacb078a823`.

The linked text slice from `crypto_sha256` through the byte before
`crypto_hmac_sha256` includes the SHA-256 instructions, inline constants
and alignment bytes. The slice is byte-identical across the three ARM64
runners (896 bytes, SHA-256
`8c341cfdb8ad9f28a3c84008c8993ba79f1059ac316539aee04885fcbb174744`).
The three x86-64 runners also agree (1,200 bytes, SHA-256
`b022387787ecadcf7a4b1bdd10decabaa2cabff7ccfa158e2b24d5f1775a3a31`).
The Linux RISC-V slice is 1,344 bytes with SHA-256
`fedb577802d60a6a606fff69f6c51e418af8dcd7b35f114f3712f3601bde19d8`.

A fresh Lean 4.29.1 replay compiled the 50 proof modules in the linked
theorem's dependency closure using the frozen expected and external ISA
archives. The linked theorem's axiom audit reported `propext`,
`Classical.choice` and `Quot.sound`.

The [loaded-callee theorem](../../lean/Proofs/QuicTlsHashCalleeImage.lean)
derives that the call reaches an executable mapping of the measured slice
on ARM64 and RISC-V, and reaches the measured slice in the x86-64 total
memory model. It uses the caller frame to show that the prologue preserves
the slice at the linked target. The contract for executing the SHA-256
implementation remains an explicit assumption at that target.

The [x86-64 caller trace theorem](../../lean/Proofs/QuicTlsHashX86_64Trace.lean)
proves equal architectural observations for two permitted entries with
equal public inputs, through ten fetched instructions before the callee
and eight fetched instructions after it. The observations contain each
instruction's PC, successor PC and stack word access. The SHA-256
implementation's internal trace and physical timing are outside this
statement.

Both the loaded-callee and x86-64 trace theorems replayed against the
independently frozen expected-only archives in a fresh 52-module proof
build. Their axiom audits reported `propext`, `Classical.choice` and
`Quot.sound`.

The [ARM64 caller trace theorem](../../lean/Proofs/QuicTlsHashARM64Trace.lean)
matches all ten prefix and seven suffix PCs and successor PCs across
public-equivalent permitted entries. The projection records the actual
addresses of the six pair stores and six pair loads. The final successor
PC is the original public return address. An independent 34-module
replay reported only `propext`, `Classical.choice` and `Quot.sound`.

The [RISC-V caller trace theorem](../../lean/Proofs/QuicTlsHashRISCV64Trace.lean)
matches the architectural PC, successor PC, instruction width and stack
word accesses across public-equivalent permitted entries. The
observations come from the Sail instruction fetched, decoded and
retired at each of the 17 prefix and 15 suffix sites. A fresh
13-module replay reported only `propext`, `Classical.choice` and
`Quot.sound`.

The [end-to-end trace theorem](../../lean/Proofs/QuicTlsHashEndToEnd.lean)
composes the caller with a trace-labelled contract for the measured
`crypto_sha256` implementation at the linked address. At the call, the
proof derives code identity and the callee's input address, output
address, stack pointer, continuation address and transcript length.
All admitted completed executions with equal public metadata have the
same prefix, callee and suffix architectural observations. Each
permitted pair has a completed execution. The callee contract explicitly
covers the SHA result, trace footprints, absence of OS calls, callbacks
and publications, and a length-dependent retirement bound. The fresh
56-module replay reported only `propext`, `Classical.choice` and
`Quot.sound`. The table below lists the owners of the assumptions.

| Boundary | Target profiles | Owner and conditions |
|---|---|---|
| Loader and code | Linux, macOS and Windows ARM64 and x86-64, and Linux RISC-V | The loader supplies the exact linked images at the recorded common slide and keeps them mapped. It keeps each instruction fetch executable and outside the caller and crypto write regions. |
| ABI and buffer ownership | All seven profiles | The enclosing TLS caller supplies the aligned ByteList and digest extents independently of the embedded count, private stack, public return location and disjoint mutable regions. It retains those loans through return and owns invocation timing and result disclosure. |
| Access checks | ARM64, x86-64 and Linux RISC-V | The ARM64 mapping supplies checked permissions. The x86-64 host supplies permissions for the total memory model. The RISC-V Linux boundary supplies the pinned Sail CPU and ordinary RAM translation, physical separation, permissions and stable mappings. |
| SHA execution and effects | All seven profiles | The crypto contract owner supplies the actual fetched execution relation and complete trace for the hashed text slice at the linked target. The assumed relation establishes the SHA result, stack, memory, control-flow and effect guarantees. |
| Timing model | Each ISA and OS profile above | The deployment owner supplies data-independent instruction latency for the used caller and crypto instructions and a timing policy that interprets equal architectural observations as equal timing under equal public environment inputs. |
