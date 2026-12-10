# `quic_stream_reset_acked` development evidence

The [registered Section 8 baseline](../formal/quic-stream-reset-acked.md)
adds profile-specific linked and runtime conditions to the scoped development
proofs recorded here.

RFC 9000 §3.1 makes the sending half terminal when a packet carrying its
RESET_STREAM is acknowledged. RFC 9002 §6 supplies the packet recovery
rules. The pinned ETHLIB revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`
has no matching transition for this recovery flag. The helper's
[authoritative layout and requirements](../../include/state.inc) encode the
transition by setting `SF_FIN_ACKED` (bit 6) in the stream's `S_FLAGS` word
at slot offset 48. The [Lean reference](../../lean/Reference/QuicStreamResetAcked.lean)
accepts all 64-bit words and returns the word with bit 6 set and status
`QUIC_OK`. The [Lean vector check](../../tests/lean/QuicStreamResetAckedVectors.lean)
also proves bit 6 is set and the other bits are unchanged for every input.
[RFC 9000 §3.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.1),
[RFC 9002 §6](https://www.rfc-editor.org/rfc/rfc9002.html#section-6).

## Entry assumptions and baseline claims

The caller supplies a running ABI state, a public entry and return path,
exclusive access to a live aligned little-endian flags word and a valid
accessible eight-byte extent separate from code, constants and stack.
The flags word is the declared state input. Equal reference words imply
equal stored words, independent of other prior memory contents under the
entry assumptions. For each ISA the checked term supplies every field in
the [baseline](../../lean/Proofs/Baseline.lean).

| Baseline fields | Proposition or applicability for this leaf |
| --- | --- |
| Reference status, sufficient capacity, reference output, prior contents independence | Every admitted entry returns zero and updates exactly one eight-byte word to the reference value. The eight-byte precondition is sufficient. Equal reference words yield equal results. |
| Memory bounds and effects | The modeled access trace covers the flags read and write and, on x86-64, the entry return slot read. The memory frame preserves every byte outside the flags word. |
| Calling convention and callee preconditions | Control reaches the ABI return address and preserves the modeled nonvolatile state. The helper has no callees. x86-64 reads the initialized return slot and advances RSP by eight. ARM64 and RISC-V return through the link register with unchanged stack pointers. |
| Rollback, commit propagation, resource ownership, lifetime, pending access, cancellation safety, double release and transferred obligations | The exact effect is one synchronous word update and success. There is no failure branch, allocation, release, retained borrow or ownership transfer. |
| Concurrency and memory ordering | The frame applies within the exclusive word borrow. The caller serializes access to a shared word. The instruction sequence has no synchronization operation. |
| Termination and progress | Finite fetched execution uses three x86-64 instructions or five ARM64 and RISC-V instructions. There is no wait, callback or environment action. |
| Confidentiality, public control and addresses, caller obligations, timing model, permitted disclosure and other timing claims | Entries sharing the public input addresses have the same modeled instruction and access trace. The updated word reveals the old bits other than bit 6, which is set. Architectural trace coverage leaves microarchitectural timing and caller handling of results outside the claim. |
| Interaction reference, effect paths, queued ownership and integration claims | The only effect path is the synchronous update and return. There are no queued actions or OS interactions. The surrounding recovery state machine and its commit behavior require caller-level evidence. |

On each ISA, `quic_ref_acked` preserves the existing generation-aware
stream lookup and missing-slot branch. The reset acknowledgement arm now
passes the address of the resolved slot's flags word. The caller ignores
the helper status. Caller correctness and its control flow are outside the
leaf theorem.

The x86-64 decoder handles the three exact linked encodings and applies
X86Lean instruction semantics to the decoded instructions. Read, write
and executable permissions, along with the ABI return slot, are entry
assumptions. The ARM64 claim uses Arm64 Lean's fetch/decode step relation
and preserves the modeled vector registers and FPSR. x86-64 preserves
modeled XMM, MXCSR and MMX state. ARM64 FPCR and x86-64 x87 control and
status lie outside those models.

RISC-V uses Sail fetch, decode and the generated handlers for the five
reachable integer instructions, with a checked expansion for the two
compressed instructions. The theorem assumes stable Linux user mappings
and ordinary RAM for a load and store to the same physical word, disjoint
from the protected physical footprint even under aliasing. The footprint
covers code and translation structures. At an entry address congruent to 2 modulo 4, the final compressed return
can fetch two following bytes. The registered word-aligned entry
keeps every fetch inside the 16-byte leaf. The full Sail dispatcher is
outside the restricted leaf harness.

## Replayed claims

The dependencies are Arm64 Lean
`b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`, X86Lean
`2a32a6ec0b5ddfe625f3720ac647082830390917`, RISC-V Sail
`51c635c460125ac87955d061fcd902ce03b8011f` and Lean Sail
`079463134b9c50450b8393e1566a09fc492a34d9`.

| ISA | Fetched theorem | Candidate-free expected OLean archive SHA-256 |
| --- | --- | --- |
| ARM64 | [`Quic.StreamResetAcked.ARM64.equal`](../../lean/Proofs/QuicStreamResetAckedARM64.lean) | `e55ddb9b18892838a5a3121dcdb9137cbff91f2c6e9968a0212554a0a2b08f37` |
| x86-64 | [`Quic.StreamResetAcked.X86_64.equal`](../../lean/Proofs/QuicStreamResetAckedX86_64.lean) | `4f16463727662d9f1a658792a7a8d1532fa8e8f9abc6da8161932637afc0303f` |
| RISC-V | [`Quic.StreamResetAcked.RISCV64.equal`](../../lean/Proofs/QuicStreamResetAckedRISCV64Equal.lean) | `0fab05075508834c0958f0ed390ec83595e189edb50ee3badbe78bd6df89ff96` |

The proof-free source closure was frozen at `1864fea`, source archive
SHA-256 `2c470019da755b9c4a81fd3d01a0ea9789c910ebffb9c042d7815c33c76f1283`.
Fresh replay used Lean 4.29.1 and the pinned dependencies. Each candidate
matched its frozen expected type and passed `leanchecker`. The axiom
audits found only `propext`, `Classical.choice` and `Quot.sound`.

## Built images and tests

Eight vectors from the function requirements passed for the Lean reference
and isolated Linux leaves from `cd6ebc8e074c5bf7c948cd4fa0734da1ba6f7c1a`
with sentinel words on either side of the flags word. The full Linux runners
also passed on all three ISAs. Linux used native x86-64 and QEMU for ARM64
and RISC-V.

| ISA | Linked development runner profiles | Leaf bytes | Leaf SHA-256 |
| --- | --- | ---: | --- |
| x86-64 | Linux, Windows, macOS | 7 | `1eb9efde72f44ec771e69a7b3cd3f580cd843a745137dbe5467db41f5d4a1ee7` |
| ARM64 | Linux, Windows, macOS | 20 | `6763a639702dd06f4f900a5a12a61088333562b548a9c9d8445b3be47353867b` |
| RISC-V | Linux | 16 | `2ed1f47e4f3933b66e02ce46d7bea92d07bf8ca3c46fa883652078a36eb51660` |

The development linked-leaf checker compared the model bytes with all seven
sealed runners and checked scoped relocation and section properties. The
manifest SHA-256 is `efed3f423c517e6062d41730cc260204ac058fdfac9a807a2190770280838bb3`.
The linked-check log SHA-256 is `81a94a61480dfe45071523ef47eafe9f2f5d1e00c42abe35c25ab6cb27016a13`.
The Linux test log SHA-256 is `580a22b89d2e22a262e9e4a717d64651540e0569a75020472472123b0c3a3ed8`.
The binary comparison trusts the development checker and pinned LLVM
tools. For Mach-O the checker uses the externally pinned leaf length and
LLVM's dyld relocation tables.

Section 8 checked status remains open pending official CI, runtime loader
and binding correspondence, and the surrounding caller and native
dispatch proofs. Windows and macOS received linked-image checks.
