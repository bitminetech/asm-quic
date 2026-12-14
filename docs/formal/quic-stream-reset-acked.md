# `quic_stream_reset_acked` development verification

## Registered Section 8 baseline

The [stream contract](../reference/streams.md#function-quic_stream_reset_acked)
registers proof ID `equal` for all seven core profiles. After a packet carrying
RESET_STREAM is acknowledged, the helper sets `SF_FIN_ACKED` (bit 6) in the
eight-byte little-endian `S_FLAGS` word at stream slot offset 48. The
[Lean reference](../../lean/Reference/QuicStreamResetAcked.lean) accepts every
initial flags word and returns status zero and the word with bit 6 set. The
transition follows RFC 9000 §3.1 and RFC 9002 §6. The pinned ETHLIB revision
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` has no matching transition for
this recovery flag. [RFC 9000 §3.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.1),
[RFC 9002 §6](https://www.rfc-editor.org/rfc/rfc9002.html#section-6).

| ISA | Target profiles | Expected module | Theorem provider |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected.QuicStreamResetAckedX86Baseline](../../lean/Expected/QuicStreamResetAckedX86Baseline.lean) | [Proofs.QuicStreamResetAckedX86Baseline](../../lean/Proofs/QuicStreamResetAckedX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Expected.QuicStreamResetAckedARM64Baseline](../../lean/Expected/QuicStreamResetAckedARM64Baseline.lean) | [Proofs.QuicStreamResetAckedARM64Baseline](../../lean/Proofs/QuicStreamResetAckedARM64Baseline.lean) |
| RV64GC | Linux | [Expected.QuicStreamResetAckedRVBaseline](../../lean/Expected/QuicStreamResetAckedRVBaseline.lean) | [Proofs.QuicStreamResetAckedRVBaseline](../../lean/Proofs/QuicStreamResetAckedRVBaseline.lean) |

Within `Quic.StreamResetAcked.X86_64`, `Quic.StreamResetAcked.ARM64` and
`Quic.StreamResetAcked.RISCV64`, `linux_equal`, `windows_equal` and
`macos_equal` establish `LinuxExpected`, `WindowsExpected` and
`MacosExpected` for their supported profiles. The [shared expected contract](../../lean/Expected/QuicStreamResetAckedContract.lean)
applies the Section 8 requirements to the fetched executions.

Every admitted execution returns zero and stores the reference word.
Every byte outside the flags word is preserved. The word is both the
declared input and output, and the updated bytes depend only on that word.
Execution retires three instructions on x86-64 and five on ARM64 and RV64GC.
The update is synchronous and completes before returning. The leaf has no
callees, allocations, releases, retained borrows, pending accesses, ownership
transfers, synchronization operations, callbacks or OS effects. The enclosing
recovery path is responsible for commit propagation.

## Entry and runtime premises

| Runtime condition | Who establishes it |
|---|---|
| The live flags word is eight-byte aligned, has eight independently accessible readable and writable bytes with a non-wrapping extent, and is separate from code, constants, the caller continuation and the stack return slot. | The caller and its stream-slot allocation and memory-permission contracts. |
| The caller owns the slot and lends the flags exclusively for the call. Access to a shared word is serialized, including through aliases, callbacks, native threads and DMA. | The caller, allocator and scheduler. The leaf performs an ordinary read-modify-write. |
| Recovery has acknowledged the packet containing the stream's RESET_STREAM and resolved its frame reference to the live stream slot through the generation-aware lookup. | The enclosing recovery path. The leaf accepts every initial flags word. |
| The core ABI passes the flags pointer in RDI, x0 or a0. x86-64 has a clear direction flag and RSP modulo 16 equal to 8 at entry, with an initialized, readable return slot containing the canonical continuation. ARM64 and RV64GC use a 16-byte-aligned stack and the continuation in LR or ra. | The core caller and platform stack contract, including the internal core calling convention on PE and Mach-O. |
| ELF loads at linked VAs. PE and Mach-O admit a common page-aligned slide. The entry, call and continuation bytes are intact and executable at their runtime positions, and the call reaches the leaf. | The runtime loader and binding environment. The linked checker verifies file-backed executable positions, exact displacement and relocation separation. Lean proves the direct target equation under the admitted slide. |
| RV64GC runs in Linux user mode with the pinned ISA configuration, stable translation and ordinary RAM. The flags load and store resolve to the same physical word, separate from the protected physical footprint for executable code and page tables. | The Linux/Sail environment and caller through the invocation-scoped RAM grants and protected-footprint premises. |
| The reached fetch, decode and execution models describe the corresponding target instructions. | ISA and platform model owners, including the reviewed x86-64 LLVM mapping and the reached Sail handlers. |

x86-64 performs one unlocked memory `orq` with an eight-byte read and write,
then clears the status register and reads the eight-byte return slot. It
advances RSP by eight and preserves the other modeled GPRs, XMM, MXCSR, MMX,
FS/GS bases and DF. ARM64 reads and stores the word using x9, clears x0,
returns through x30 and preserves SP, other modeled GPRs, vector state and
FPSR. The ARM64 FPCR and x86-64 x87 control and status lie outside the
respective state models.

RV64GC reads and stores the word using t0 and returns through ra. It
preserves the represented registers except PC, staged next PC, a0 and t0.
The model uses Sail fetch and decode and the reached integer handlers,
with their checked expansion for both compressed instructions. The
word-aligned integrated entry has four-byte Sail fetch granules at offsets
0, 4, 8 and 12, and a two-byte fetch at offset 14. The fetch at offset 12
includes both compressed instructions. All fetched bytes lie within the
16-byte leaf. Fetch and store grants use the invocation's entry controls and
protected physical bytes. The load grant also requires equality of the eight
physical flags bytes with their entry values. The load proof establishes that
equality because staging the load changes only the next PC. The
[mutable flags lemma](../../lean/Proofs/QuicStreamResetAckedRISCV64.lean)
shows that a word patch can change a flags byte within the protected frame.

## Confidentiality and timing

The profile, entry, flags and stack addresses, continuation and access
extents are public. The initial flags and unrelated state are private.
Status zero and the complete updated word are permitted disclosures. This
word reveals the old bits other than bit 6. Equal public coordinates
determine the retired PCs, data addresses, widths and instruction count.
The caller controls when to invoke the helper and how to use the results.
Raw scratch registers and condition flags are outside the interface outputs.

The [timing contract](../../lean/Expected/QuicPut24Contract.lean) assumes
value-independent costs for the reached fetches, memory accesses and
instruction retirement under equal public histories, including the
x86-64 memory read-modify-write and return. Under that contract equal
public coordinates yield equal modeled duration. Physical leakage and
application-level timing remain outside this scope.

## Current linked registration

The theorem quantifies over the linked entry address. Its registered list fixes
the signed displacement from that entry to each call and the width of the
first continuation instruction. CI extracts this list from the expected Lean
module, checks the symbol in the linked image, decodes the direct targets and
compares every caller, displacement and continuation width. The evidence
records the exact addresses and binary hash per target. The coordinates
below describe an earlier development build.

## Linked development builds

The [linked checker](../../tests/verification/check_stream_reset_acked_baseline_linked.py)
binds the Lean images to the seven integrated runners from
`99c3dd5aed0950ea16baee24416c7f1e6c0a5e85`. The runner manifest SHA-256 is
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`.
Each runner has one direct incoming edge from `quic_ref_acked`. The checker
validates the encoded displacement, compares the call offset and continuation
width with the Lean registration, and verifies executable file mappings and
relocation separation for the leaf, call and continuation. The listed
addresses are linked VAs and use the preferred image base on PE.

| Target | Entry | Call | First continuation |
|---|---|---|---|
| Linux x86-64 | `0x240610` | `0x23f52a` | `0x23f52f` |
| Linux ARM64 | `0x2504c0` | `0x24f248` | `0x24f24c` |
| Linux RV64GC | `0x551d0` | `0x54108` | `0x5410c` |
| Windows x86-64 | `0x14001bf50` | `0x14001ae6a` | `0x14001ae6f` |
| Windows ARM64 | `0x14001a090` | `0x140018e18` | `0x140018e1c` |
| macOS x86-64 | `0x100011c60` | `0x100010b7a` | `0x100010b7f` |
| macOS ARM64 | `0x1000111a0` | `0x10000ff28` | `0x10000ff2c` |

| ISA | Image bytes | Image SHA-256 |
|---|---|---|
| x86-64 | 7 | `1eb9efde72f44ec771e69a7b3cd3f580cd843a745137dbe5467db41f5d4a1ee7` |
| ARM64 | 20 | `6763a639702dd06f4f900a5a12a61088333562b548a9c9d8445b3be47353867b` |
| RV64GC | 16 | `2ed1f47e4f3933b66e02ce46d7bea92d07bf8ca3c46fa883652078a36eb51660` |

The binary check relies on the development checker and pinned LLVM tools.
For x86-64 the [LLVM mapping](../../tests/verification/stream-reset-acked-x86_64-llvm23.json)
matches the exact instruction bytes, boundaries and mnemonics against the
reviewed Lean constructors. The Mach-O checks use the pinned leaf length and
LLVM's dyld relocation tables. Caller layout, lifetime, argument setup and
generation-aware recovery require separate verification.

## Vectors

Eight boundary vectors passed in Lean and in the isolated leaf linked
from the integrated `quic.o` on Linux x86-64, ARM64 and RV64GC and macOS
ARM64. These vectors check status, the updated word and the adjacent sentinel
words. Lean also checks preservation of the other bits for every input.
The integrated runners passed four existing vector bundles, twelve
scenarios and ABI and stack checks on the same four profiles. Linux
x86-64 and macOS ARM64 ran natively, and Linux ARM64 and RV64GC used QEMU.
Both Windows profiles and macOS x86-64 received static development checks.
The rerun's six-log checksum list has SHA-256
`3f6716c805f7bfe843c21a7eb1f5746fe08de143df8d5e888aeae409d2d6ef48`.

## Replay and checked status

The candidate-free expected source commit is
`d81fe57e9727af87b8d670bb04b4922a2736c909` with source archive SHA-256
`3e25bdbd72018fe8f6bc3d7ba20dd9b28cb1d7925ac656fe63c48ce64ddbb4e5`.
The [replay driver](../../tests/verification/check_stream_reset_acked_baseline.py)
uses independent expected-only archives and the pinned Put24 ISA roots.
The definition-only `Proofs.Baseline` olean reproduced from the source seal
is byte-identical in all three roots, with SHA-256
`f23283aa6df1220a142cd0c63f94a265b09ddc00a4252816e9a3285cf1eaadd9`.

| ISA | Expected-only olean archive SHA-256 |
|---|---|
| ARM64 | `daaf791b88ec749398d0027553cd99c63b0eebd30453e3e2d4cbd0041dd3b9bf` |
| x86-64 | `5122570972930c834aef13c77dee38df38c50f27d397b1ba9051fae27594625d` |
| RV64GC | `531e6e57efa9897702ea541e907a050f779e26fbffc9ed7df7f259fafa1b4452` |

The independently sealed replay manifest has SHA-256
`fa391fe27d000a9a3855ec2fd791e8e6ec39ed3e763886f7334144e7385f8152`.

Lean 4.29.1 matched all seven theorem declarations and providers against
the sealed expected statements. Each audit reported exactly `propext`,
`Quot.sound` and `Classical.choice`. Fresh `leanchecker` replay passed for
all three ISA modules. The RV64 mutable-flags lemma uses the same
allowed axioms, with audit log SHA-256
`600366811f75217a5778e8a291a9a5b50cdb11125470ac76871f8d7390871f92`.
The replay log SHA-256 is
`e66c56005cb2c1c0768478652f4c8ebb1c8b664d7e33b8207ae4f6fa7c04b293`.

The Section 8 checked marks remain open pending official CI statement,
kernel and artifact validation, runtime loader and binding correspondence,
verification of the enclosing recovery paths and their entry premises,
and validation of the restricted x86 decoder and Sail dispatcher against
native execution.
