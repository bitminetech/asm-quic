# `quic_elicit` development evidence

The [registered Section 8 baseline](../formal/quic-elicit.md) uses these
scoped models and records the exact integrated runner and entry premises
for each of the seven profiles.

The [Lean reference](../../lean/Reference/QuicElicit.lean) uses the packet
flags representation in the [function requirements](../reference/packets.md#function-quic_elicit)
and the ack-eliciting and in-flight definitions in [RFC 9002 §2](https://www.rfc-editor.org/rfc/rfc9002.html#section-2).
The pinned ETHLIB revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` has no
matching packet-construction operation. Every 64-bit pre-call flags word is
valid. The result sets bits 1 and 2 and preserves every other bit.

## Assumptions and guarantees

A caller supplies the public entry and return path, a running ISA state,
the ABI-aligned stack and flags word, and a live, readable and writable
eight-byte flags region. Callers establish exclusive access and separation
from code and any return slot. The only store is the reference word written
back to the declared region. The flags word is the declared state input and
may affect the stored value. There are no scratch or output buffers, no
access to uninitialized stack data, and no operations after return. x86-64
reads the initialized stack return slot and increments the stack pointer by
eight. ARM64 and RISC-V return through the link register.

The models establish the reference word, status zero, a memory frame outside
the flags word, modeled register preservation and the exact instruction
count. The trace covers executed instruction sites and data addresses with
their widths. The initial flags value can affect neither trace nor status.
The updated word discloses the original bits other than bits 1 and 2, which
are set. Instruction trace equivalence addresses architectural control and
data access only. Timing of caller preparation and use of results belongs
to the caller.

There is no nonzero return, allocation, retention, ownership transfer,
release, callback, queue, synchronization primitive, blocking operation, or
OS interaction. Rollback, pending work, cancellation, delivery, deadlock
and durable integration obligations have no corresponding path in this
leaf. The caller serializes shared flags access. Enclosing recovery and
packet-builder commit behavior requires caller-level evidence. Call sites
load the same packet address or use the same saved packet register as the
old implementation, then pass the address of its flags field. The old
argument and return registers are dead at the inserted call boundary.

The RISC-V caller/environment supplies stable Linux user mappings and an
ordinary RAM lease for the same physical flags word on load and store.
The protected physical footprint excludes the flags write even under
virtual aliasing, and covers code and translation structures. For a Sail
fetch of a four-byte granule at the final compressed return, the two bytes
beyond the leaf must be fetchable and can have arbitrary values. Execution
uses Sail fetch, decode, and the five reachable generated instruction
handlers, including the integer expansions of the two compressed encodings.
The full Sail dispatcher is a separate validation boundary.

## Replayed claims

The proof dependencies are the pinned [ARM64](../../lean/Models/QuicElicitARM64.lean),
[x86-64](../../lean/Models/QuicElicitX86_64.lean), and
[RISC-V](../../lean/Models/QuicElicitRISCV64.lean) ISA models. The pin
revisions are Arm64 Lean `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`,
X86Lean `2a32a6ec0b5ddfe625f3720ac647082830390917`,
RISC-V Sail `51c635c460125ac87955d061fcd902ce03b8011f` and Lean Sail
`079463134b9c50450b8393e1566a09fc492a34d9`.

| ISA | Expected theorem | Candidate-free olean archive SHA-256 |
| --- | --- | --- |
| ARM64 | `Quic.Elicit.ARM64.equal` | `8ba6e566cb8bb78bdfbacf8235d0f51d30a2fce4126776d431c9f500ad075fe0` |
| x86-64 | `Quic.Elicit.X86_64.equal` | `8d589f7283c53917b2d1566726fab66842972a496760bdc4ed08253fee47c4bb` |
| RISC-V | `Quic.Elicit.RISCV64.equal` | `0068765b4ff07a6c530cd552bda34230fb763ae99197b290af3589506a4f8f45` |

The proof-free source closure was frozen at `87280fb` (source archive
SHA-256 `46c11724e8247374d58bc6b1cdd94fcacf026d139558d41f0300984d10beaf0f`).
Fresh replay against those archives used Lean 4.29.1 and the pinned dependencies.
Each theorem matched its frozen expected type and passed kernel replay with
`leanchecker`. The three `equal` axiom audits found only `propext`,
`Classical.choice`, and `Quot.sound`. The RISC-V compressed-expansion
lemma auditing the two reachable generated compressed handlers depends
only on `propext`.

## Built images

Eight flags vectors passed for the Lean reference and the Linux helpers from
`4d91f819a6913986dabfc97425e641e4e9d24d08`. Linux ran x86-64 natively,
ARM64 and RISC-V under QEMU. The full Linux runner passed on all three,
including packet vectors, handshake and loss scenarios, and public entry
ABI checks.

The model images match the independently extracted Linux symbols byte for
byte. The pinned development linked-leaf checker compared these images with
all seven linked runners. The manifest SHA-256 is
`51eec3ec3ac2925b00fa9ff4db57733a77e8b63f1f58a7d40f4ffae5186ad74b`.
The seven-target check log SHA-256 is
`d026fc082e06e7a2ac010fb97381e2ce0e37268977dd69bf0c9e9e92792498ca`.
The Linux run log SHA-256 is
`a8b380934b998d26161b2e9afb5a6c885271713db39f8e7e3ddd9015a86d56f3`.

| ISA | Linked runner profiles | Bytes | Leaf image SHA-256 |
| --- | --- | ---: | --- |
| x86-64 | Linux, Windows, macOS | 7 | `702f47b76cbaf10e262c67f4f2d925f8526489c34b8d7cefca45413c7f3ee49e` |
| ARM64 | Linux, Windows, macOS | 20 | `7b58eac0955cf60c7ba6e85f06c673866fbc1bfb36a5a69984895b898e604f2f` |
| RISC-V | Linux | 16 | `7bd2b56ac60b2e17ec4f8736d88202455df0a844ef1d6cbd95b6f863a626f9b9` |

Binary checks trust the linked-leaf checker and the pinned LLVM tools
including dyld-table decoding for Mach-O. The Mach-O check uses the pinned
leaf length. Section 8 checked status remains open pending official CI,
runtime loader and binding correspondence, and proofs of surrounding caller
and native dispatch paths. The proofs preserve ARM64's represented vector registers and FPSR, x86-64's
represented XMM, MXCSR and MMX state, and all represented RISC-V registers
except PC, staged next PC, status and temporary. ARM64 FPCR and x86-64 x87
control and status are outside the respective state models.
