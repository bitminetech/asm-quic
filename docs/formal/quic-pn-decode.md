# `quic_pn_decode` development verification

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds. The RV64 continuation in `quic_open` occupies four bytes. The call and continuation together occupy eight bytes.

## Registered Section 8 baseline

The [packet protection contract](../reference/packet-protection.md#function-quic_pn_decode)
registers proof ID `equal` for seven core profiles. The
[Lean reference](../../lean/Reference/QuicPNDecode.lean) retains the ETHLIB
reconstruction at commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
The [arithmetic bridge](../../lean/Proofs/QuicPNDecodeReference.lean) proves
equivalence for every 64-bit input. Invalid widths and largest values
produce status 2. Invalid truncated or reconstructed numbers produce
status 3. NONE makes the expected number zero.

| ISA | Profiles | Expected statements | Proof providers |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicPNDecodeX86Baseline](../../lean/Expected/QuicPNDecodeX86Baseline.lean) | [QuicPNDecodeX86Baseline](../../lean/Proofs/QuicPNDecodeX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicPNDecodeARM64Baseline](../../lean/Expected/QuicPNDecodeARM64Baseline.lean) | [QuicPNDecodeARM64Baseline](../../lean/Proofs/QuicPNDecodeARM64Baseline.lean) |
| RV64GC | Linux | [QuicPNDecodeRVBaseline](../../lean/Expected/QuicPNDecodeRVBaseline.lean) | [QuicPNDecodeRVBaseline](../../lean/Proofs/QuicPNDecodeRVBaseline.lean) |

The [shared expected contract](../../lean/Expected/QuicPNDecodeContract.lean)
applies the Section 8 predicate to all complete fetched executions. Success
writes a little-endian number below 2^62. Both error statuses write the
defined zero to the eight-byte result. Every other byte is preserved.
Status and result are independent of the prior result bytes. The four
fixed extents suffice for every input. The leaf does no allocation,
release, transfer, callback, OS operation or queued work. The caller
`quic_open` supplies a private stack word and checks status before
continuing packet processing.

## Entry and runtime premises

| Runtime condition | Who establishes it |
|---|---|
| Four naturally aligned little-endian words have independent eight-byte accessible extents. The inputs are readable and the result is writable. | The caller and memory-permission contract. |
| The result is disjoint from inputs, executable text, call, continuation and the x86-64 return slot. The immutable input and exclusive result borrows stay valid through return, including against physical aliases, concurrent code, callbacks and DMA. | The caller, allocator and scheduler. |
| Pointers and return state follow the core ABI on ELF, PE and Mach-O. x86-64 has clear DF, RSP modulo 16 equal to 8, canonical code and continuation, and a readable return slot. ARM64 and RV64GC have a 16-byte-aligned stack and the continuation in LR or ra. | The caller and core ABI. |
| ELF loads at the linked virtual addresses. PE and Mach-O can use a common page-aligned slide without wrap. The leaf, call and continuation instruction are intact and executable. | The loader and binding environment. Static mappings and relocation separation are checked. Lean proves that the common slide preserves the direct displacement. |
| RV64GC runs in Linux user mode with the pinned ISA settings, stable translation and ordinary RAM. The result's physical extent is disjoint from protected input, code, fetch padding and translation structures. | The platform and caller under the scoped Sail ordinary-RAM assumptions. |
| The reached ISA models, restricted decoders and access observations describe the corresponding hardware. | The ISA model and platform owners. |

The leaf retires 55 instructions on x86-64, 44 on ARM64 and 51 on RV64GC.
The x86-64 return reads eight bytes and advances RSP by eight. ARM64
and RV64GC preserve the stack pointer and return through the incoming
link register. All three preserve nonvolatile registers and modeled
ambient state. RV64GC's terminal compressed return at offset 180 fetches
four bytes from a word-aligned address. This includes the first two bytes
of the following linked alignment nop, `13 00` at offsets 182–183.

## Confidentiality and timing

The target, code, four argument addresses, stack and continuation are
public. The input words and previous result bytes can all vary while
the retired PCs, three input loads, one result store, and return stay
identical in address and width. The result word and status are the ABI
disclosures. The caller controls timing and use of these disclosures.

The [timing model](../../lean/Expected/QuicPut24Contract.lean) assumes
value-independent costs for reached instructions and ordinary RAM
accesses under equal public machine histories. This covers variable-count
register shifts, conditional moves or selects, and the return. ARM64 DIT
use requires a platform-established setting and applicable instruction
coverage. Physical timing, speculation and caches remain outside the
architectural trace result.

## Linked development builds

The [linked checker](../../tests/verification/check_pn_decode_baseline_linked.py)
uses runner manifest SHA-256
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`
for assembly commit `99c3dd5aed0950ea16baee24416c7f1e6c0a5e85`.
It checks exact image bytes, decoded instruction boundaries, modeled
fetch widths, executable file mappings and relocation separation for
the leaf, terminal padding, direct call and continuation. Each artifact
has one incoming direct edge, from `quic_open`. LLVM disassembly, the
format parsers and the reviewed ISA model correspondence are trusted by
this static check.

| ISA | Call offset from leaf | Call bytes | Continuation bytes |
|---|---:|---|---|
| x86-64 | `0x43d` | `e8 be fb ff ff` | `48 85 c0` |
| ARM64 | `0x450` | `ec fe ff 97` | `80 07 00 b5` |
| RV64GC | `0x45c` | `ef f0 5f ba` | `71 e9` |

| Profile | Linked entry | Focused harness | Integrated vectors |
|---|---:|---|---|
| Linux x86-64 | `0x238510` | Pass | Pass |
| Linux ARM64 | `0x2486c0` | Pass via QEMU | Pass via QEMU |
| Linux RV64GC | `0x4e650` | Pass via QEMU | Pass via QEMU |
| Windows x86-64 | `0x140013e50` | — | Runtime unavailable |
| Windows ARM64 | `0x140012290` | — | Runtime unavailable |
| macOS x86-64 | `0x100009b60` | — | Runtime unavailable |
| macOS ARM64 | `0x1000093a0` | Pass | Pass |

The focused harness passed 326,872 calls per runnable profile. It checks
malformed inputs, window limits, expected number 2^62, input preservation,
result guards and zero on failure. Eight `quic_open` error cases preserve
packet, workspace and result bytes. The corresponding 326,872 decoder
cases passed against the sealed Lean reference with separate RFC 9000
expected results. The four runnable integrated profiles passed four
vector bundles, twelve scenarios and the ABI and stack checks. The focused
macOS ARM64 test used a copy of the development object with only the
two test symbols' Mach-O visibility bits changed.

| Evidence | Log SHA-256 |
|---|---|
| Linux x86-64 focused and integrated | `b5f3fac19ecc91ebe62e7491219f791a8b2587f60d93cb6a436393c0a28eecdb` |
| Linux ARM64 focused and integrated | `8b5403521ce15cf04048ff55e946ea94d0aa16b56bc35ac0f6f5470fc35379a2` |
| Linux RV64GC focused and integrated | `f8afcb4c994dfc65e4f6819c51042a27e64428b575d6b37df25e23f345a1cec6` |
| macOS ARM64 focused | `cd41f28d8da74f6fc25c43d3bd10345ff7b7ef028c351942f6d3d0854bac7fe6` |
| macOS ARM64 integrated | `fa7e6dbbf4461d4f3343e8f79b755d973175540ad7f63e2743ca56de228f64fa` |
| Lean reference vectors | `a3a385f6b726207ff5ce246c036a94bf55c61ffaff80ee8d2ad37ea986d73b95` |

## Replay and checked status

The candidate-free expected source commit is
`07b74a4c05b268bcf6ece8502e38253916c69c29`, with source archive SHA-256
`9fb1626fd11e729dfb4059fa8bae6636ab96e8c69b4f2ca4d275ce6df0661847`.
The [replay driver](../../tests/verification/check_pn_decode_baseline.py)
uses the independent expected-only archives and pinned Put24 ISA roots.
The pinned ETHLIB Packet and Wire source digests are recorded in the
[reference provenance](../models/quic-pn-decode.md).
The four extracted definitions matched those pinned sources byte for byte.

| ISA | Expected-only OLean archive SHA-256 |
|---|---|
| ARM64 | `b63f7374c6e99926d9525d836353b91815eaefdf7e57ce8fd389957273e9cdc8` |
| x86-64 | `641cf508d22fc67b27bbeb13b219197acfeb5446e0af972610ac2535e0af81cd` |
| RV64GC | `50e7e63f75efd2d53db84db29709500f4dcafaf44bb9135eeb965de290309a74` |

The independently sealed replay manifest SHA-256 is
`88621d1819ad9a0ac913a3aeed20afd2e5d1ebd65ae0386739f1e124a935c14d`.

Lean 4.29.1 matched all seven theorem types and declaration providers
against the sealed expected statements. The axiom audit found only
`propext`, `Quot.sound` and `Classical.choice`. Fresh `leanchecker` replay
passed for all three ISA proof modules. The replay log SHA-256 is
`d739fda600f3898281d7d72e681582cb4e701406d1b83454725d8d95979b660a`.

The official Section 8 checked mark remains open pending real deployment
and CI checks, including runtime loader and hardware correspondence and
checked composition with `quic_open`.
