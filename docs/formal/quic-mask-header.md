# QUIC header masking verification

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

`quic_mask_header` takes three aligned eight-byte buffers. The writable state
contains the first byte of the packet, four candidate packet-number bytes and
three bytes of padding. The width input is a little-endian integer from 1 to 4.
The mask input holds the five header-protection bytes. Every permitted call
returns `QUIC_OK`. The output changes only byte zero and the first `width`
bytes of the packet-number window. The first-byte high bit selects the four-bit
long-header or five-bit short-header rule.

The Lean contract applies EthLib's pinned `maskByte` and `applyMask` terms to
the gathered bytes at packet-number offset 1 in the staged layout. The
extraction retains the `Fin 4` alias from the pinned `Packet.lean` because the
full import reaches an incompatible `EthLib.Base.Bytes` module. The proof
of the packed representation covers all four widths and every state and mask
word. [EthLib Protection.lean at c8ebfeda](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Protection.lean)
and [RFC 9001 §5.4.1](https://www.rfc-editor.org/rfc/rfc9001#section-5.4.1).

The fixed architectural trace retires 17 instructions per ISA. It contains
three eight-byte argument reads and one eight-byte state write, plus the
return-address read on x86-64. Paired executions may differ in all eight bytes
of each input. The equality hypothesis fixes the ABI addresses, loaded code
and return control context. This covers value-independent control flow and
memory addresses at the leaf boundary, including a confidential packet-number
width. Hardware timing, speculation and the full packet-protection caller
chain remain deployment obligations under
[RFC 9001 §9.5](https://www.rfc-editor.org/rfc/rfc9001#section-9.5).

## Registered Section 8 baseline

The [packet protection contract](../reference/packet-protection.md#function-quic_mask_header)
registers proof ID `equal` for seven core profiles. The
[shared expected contract](../../lean/Expected/QuicMaskHeaderContract.lean)
applies the Section 8 predicate to every complete admitted fetched execution.
The [reference bridge](../../lean/Proofs/QuicMaskHeaderReference.lean)
connects the exact EthLib extraction to the eight-byte little-endian update.

| ISA | Profiles | Expected statements | Proof providers |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicMaskHeaderX86Baseline](../../lean/Expected/QuicMaskHeaderX86Baseline.lean) | [QuicMaskHeaderX86Baseline](../../lean/Proofs/QuicMaskHeaderX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicMaskHeaderARM64Baseline](../../lean/Expected/QuicMaskHeaderARM64Baseline.lean) | [QuicMaskHeaderARM64Baseline](../../lean/Proofs/QuicMaskHeaderARM64Baseline.lean) |
| RV64GC | Linux | [QuicMaskHeaderRVBaseline](../../lean/Expected/QuicMaskHeaderRVBaseline.lean) | [QuicMaskHeaderRVBaseline](../../lean/Proofs/QuicMaskHeaderRVBaseline.lean) |

The leaf stores the entire reference word in place and leaves every other
byte unchanged. The fixed extents suffice on every admitted call and the
only status is `QUIC_OK`. The staged window is itself a reference input,
so the output is independent of unrelated memory and prior scratch
contents outside that word. The leaf has no allocation, release, transfer,
callback, OS operation or queued work.

## Entry and runtime premises

| Runtime condition | Who establishes it |
|---|---|
| The caller supplies an eight-byte readable, naturally aligned extent for each argument, a writable state word, and a width in 1–4. All state and mask bytes are accepted. | The caller and memory-permission contract. |
| The state word is disjoint from the two inputs, the leaf image, incoming call and continuation, and x86-64 return slot. Immutable input and exclusive state borrows remain valid through return, including against aliases, concurrent code and DMA. | The caller, allocator and scheduler. |
| The call follows the private core ABI. x86-64 has clear DF, RSP modulo 16 equal to 8, canonical code and continuation, and a readable return slot. ARM64 and RV64GC have a 16-byte-aligned stack and hold the continuation in LR or ra. | The caller and core ABI. |
| ELF loads at the linked addresses. PE and Mach-O may use a common page-aligned slide without wrap. Leaf, call and continuation bytes are intact and executable. | The loader and binding environment. The static checker verifies executable mappings and relocation separation, and Lean proves preservation of the direct call displacement under the common slide. |
| RV64GC uses Linux user mode, the pinned ISA settings, stable translation and ordinary RAM. The platform protects physical bytes backing the inputs, text and translation structures from overlap with the writable window. | The platform and caller under the scoped Sail ordinary-RAM grants. |
| The scoped decoders, ISA steps and access observations describe the reached hardware. | ISA model and platform owners. |

The x86-64 return reads eight bytes and advances RSP by eight. ARM64 and
RV64GC preserve the stack pointer and return through the link register.
The aligned RV64GC entry retires a compressed return at offset 54.
Sail reads a two-byte granule there, ending at offset 56 without fetching
tail padding.

The target, loaded image, argument addresses, stack and continuation are
public. The relational statement compares all admitted executions with the
same public inputs while the confidential state, entire width word and
mask may differ. The result word is disclosed to the caller. The timing
proposition assumes value-independent costs for reached instructions and
ordinary RAM access under equal public histories. Variable-count shifts,
return instructions and any relevant DIT or equivalent platform feature
require hardware correspondence.

## Caller handoff

`quic_seal` receives a nonempty header, a width at most the header length, and a
packet extent of `header_len + payload_len + 16`. Its caller establishes
`width + payload_len ≥ 4`. The packet sample ends at
`header_len - width + 20 ≤ header_len + payload_len + 16`. The entire
four-byte window precedes the sample. In `quic_unprotect`, the first read
occurs after the public extent tests `total ≥ 20` and
`pn_offset ≤ total - 20`. Those subtraction-based tests also bound the
four-byte window without an offset-addition overflow. A rejected receive
sample leaves the packet unchanged.

Both callers reuse aligned work bytes 3368–3383 for the staged window and
width while the nonce slot is dead. The 16-byte mask starts at work byte 3384.
The callers scatter four bytes and then byte zero. Inactive bytes in the
packet-number window keep their previous ciphertext values. Scattering byte
zero last gives its first-byte rule priority if a caller supplies offset zero
for a malformed packet.

On transmit, the sample and gather/scatter addresses still depend on the
send-side width when `quic_seal` derives the offset from the header length. On
receive, the handoff uses the offset from the clear header and a fixed
gather/scatter width. Subsequent `quic_open` code still uses the recovered width
to read the truncated packet number and locate the ciphertext, and accepts
or rejects the packet through AEAD. Caller-chain confidentiality through
authentication and packet publication remains open. The headroom and
non-overlap rules are in the [callable contract](../reference/packet-protection.md#function-quic_mask_header).

## Linked development images

The source is `99c3dd5aed0950ea16baee24416c7f1e6c0a5e85` with crypto
dependency `6df4597fa0c3584d5eef4f89cbc647797316853d`. The sealed development
runner manifest SHA-256 is
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`.
The [linked checker](../../tests/verification/check_mask_header_baseline_linked.py)
binds each runner against the manifest, checks every reached instruction,
and confirms both direct calls and their first continuation instructions.
The static check trusts LLVM disassembly and the ELF, Mach-O and PE
format parsers. Addresses below are before any loader slide.

| Target | Leaf | Seal call | Unprotect call |
|---|---:|---:|---:|
| Linux x86-64 | `0x2385d0` | `0x23877a` | `0x238880` |
| macOS x86-64 | `0x100009c20` | `0x100009dca` | `0x100009ed0` |
| Windows x86-64 | `0x140013f10` | `0x1400140ba` | `0x1400141c0` |
| Linux ARM64 | `0x248770` | `0x24890c` | `0x248a2c` |
| macOS ARM64 | `0x100009450` | `0x1000095ec` | `0x10000970c` |
| Windows ARM64 | `0x140012340` | `0x1400124dc` | `0x1400125fc` |
| Linux RISC-V | `0x4e710` | `0x4e8a6` | `0x4e9de` |

| ISA | Incoming caller | Call encoding | Continuation encoding |
|---|---|---|---|
| x86-64 | `quic_seal` | `e8 51 fe ff ff` | `4c 8b 5c 24 08` |
| x86-64 | `quic_unprotect` | `e8 4b fd ff ff` | `4c 8b 5c 24 08` |
| ARM64 | `quic_seal` | `99 ff ff 97` | `09 a3 34 91` |
| ARM64 | `quic_unprotect` | `51 ff ff 97` | `09 a3 34 91` |
| RV64GC | `quic_seal` | `ef f0 bf e6` | `85 62` |
| RV64GC | `quic_unprotect` | `ef f0 3f d3` | `85 62` |

| Exact leaf image | Bytes | SHA-256 |
|---|---:|---|
| x86-64 | 55 | `1346eae901dfb5d5d86da7760f313ff30f9c9fa8c6eb68e428297d6244650f05` |
| ARM64 | 68 | `094d7a7afe6c6bd3e7d11e24ae35e36d8662a110968fd0e6797c932c7a4f1b67` |
| RISC-V | 56 | `b737a644aa0d07900dd7e493dfb8b7cb6e0a31b99a99b0c17fb7334aa1e21b0c` |

The ARM64 proof fetches and decodes the exact instruction words through the
pinned semantics and checks the memory permissions and frame. The x86-64
proof uses a scoped decoder and the pinned instruction-step semantics. The RISC-V
proof uses pinned Sail fetches, validates the reached compressed instruction
expansions and assumes stable grants for ordinary mapped RAM. It includes
the full fetched retirement path through `ret` and the physical state-word
patch. Linking assumptions cover the loading of the named instruction image
and the ABI entry conditions, including scratch ownership and disjointness.

The fresh Lean 4.29.1 replay imported the independently compiled Expected
archive with SHA-256
`0b6ce9a22447e314305429661ff1223376cd8546684be9039fcece722eb73021`.
It checked the declaration providers and matched each ISA theorem and the
combined seven-profile theorem against their Expected statements. All four
axiom audits reported `propext`, `Classical.choice` and `Quot.sound`.

## Development vectors

Each runnable target passed 262,144 focused cases covering four widths, every
first byte and every mask seed, including preservation of padding, guard
bytes, width and mask. The standalone Lean reference passed the same number
of cases with an independent per-byte expectation. The macOS ARM64 focused
harness used a copy of the development object with one symbol visibility bit
changed. The integrated runner executed as sealed.

| Profile | Focused cases | Integrated vector and ABI checks |
|---|---:|---|
| Linux x86-64 | 262,144 | Pass |
| Linux ARM64 | 262,144 | Pass via QEMU |
| Linux RV64GC | 262,144 | Pass via QEMU |
| macOS ARM64 | 262,144 | Pass |
| macOS x86-64 | — | Runtime unavailable |
| Windows x86-64 | — | Runtime unavailable |
| Windows ARM64 | — | Runtime unavailable |

The four integrated profiles each passed 6 RFC 9001 cases, 1,747 generated
packet cases, 4 libp2p TLS cases, 86 certificate cases, 12 scenarios and
8 ABI and stack checks.

| Evidence | Log SHA-256 |
|---|---|
| Linux x86-64 focused and integrated | `21f6286d4db22f4f28809b32ea4d366ca41fd68f38ff0413605b3a6d5db313b5` |
| Linux ARM64 focused and integrated | `b47d030da0ed94751ba3790b5d6689a05cade8fcf46c4f80a0cde7c7904bc429` |
| Linux RV64GC focused and integrated | `01b2360112b59f0bb35a7c1429695957772f52b0bd920b90d37c7b041a8f39a4` |
| macOS ARM64 focused | `807a223d445b73f1caa2d65b9451fdb2ae44e7f689c95f1a5b5e9881ca10156c` |
| macOS ARM64 integrated | `fa7e6dbbf4461d4f3343e8f79b755d973175540ad7f63e2743ca56de228f64fa` |
| Lean reference | `0ee86557402aaaa8cfba53952597ea80924b6c309de1edf2626ee1b19cc18428` |

## Replay and checked status

The candidate-free expected source commit is
`e5478f1b4b0ab51fb0769c2122f2631e088e7715`. Its independent archive SHA-256 is
`8d25d00de45cf53f98e0b3e824244e986e94e9fa71fefa44c921acb11ddb8390`.
The archive includes the pinned EthLib `Packet.lean` and `Protection.lean`
sources. Both mask definitions and the width alias match the pinned source
text byte for byte. Their original file digests are recorded in the
[Lean reference](../../lean/Reference/QuicMaskHeader.lean). The extracted
terms have a self-contained Lean import closure.

The [replay driver](../../tests/verification/check_mask_header_baseline.py)
uses the independently sealed Expected-only archives and pinned Put24
ISA roots.

| ISA | Expected-only OLean archive SHA-256 |
|---|---|
| ARM64 | `83aa3ca730846d71c40dfedbf3903b17032a1552febfa77b3f896a29e4881723` |
| x86-64 | `1a1a8639caf751acdf43bdb60d95b05ba704f4c67d228435e319c82bfcd407eb` |
| RV64GC | `3379899d265c4587354785d1ceab963a3efca775d0afa6b7ced266070469869f` |

The independently sealed replay manifest SHA-256 is
`6480c53386776b6f7874f869bf627742fb8141976738867d9cd85892144f7695`.

Lean 4.29.1 matched all seven theorem types and declaration providers to
the independently sealed Expected statements. Each axiom audit reported
`propext`, `Quot.sound` and `Classical.choice`. Fresh `leanchecker` replay
passed for all three ISA proof modules. The replay log SHA-256 is
`4096be5c76e2a3e728499d1ee7dd207861c6dee214dc645070481d91c0178c0d`.

The official Section 8 checked mark remains open pending official build
and runtime jobs, deployment loader and hardware correspondence, and
checked composition with `quic_seal` and `quic_unprotect`.
