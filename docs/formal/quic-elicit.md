# `quic_elicit` development verification

## Registered Section 8 baseline

The [packet contract](../reference/packets.md#function-quic_elicit) registers
proof ID `equal` for the seven core profiles. The local [Lean
reference](../../lean/Reference/QuicElicit.lean) marks a packet as
ack-eliciting and in flight as defined by RFC 9002 §2. The pinned ETHLIB
revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` has no matching packet
construction operation. The flags field is the eight-byte little-endian word
at packet offset 40. Every initial word is admissible and the result is the
old word OR 6. Bits 1 and 2 are set and all other bits are preserved.

| ISA | Target profiles | Expected module | Theorem provider |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected.QuicElicitX86Baseline](../../lean/Expected/QuicElicitX86Baseline.lean) | [Proofs.QuicElicitX86Baseline](../../lean/Proofs/QuicElicitX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Expected.QuicElicitARM64Baseline](../../lean/Expected/QuicElicitARM64Baseline.lean) | [Proofs.QuicElicitARM64Baseline](../../lean/Proofs/QuicElicitARM64Baseline.lean) |
| RV64GC | Linux | [Expected.QuicElicitRVBaseline](../../lean/Expected/QuicElicitRVBaseline.lean) | [Proofs.QuicElicitRVBaseline](../../lean/Proofs/QuicElicitRVBaseline.lean) |

The namespaces are `Quic.Elicit.X86_64`, `Quic.Elicit.ARM64`, and
`Quic.Elicit.RISCV64`. The registered theorem names are `linux_equal`,
`windows_equal`, and `macos_equal` for supported profiles. They prove
`LinuxExpected`, `WindowsExpected`, or `MacosExpected`, respectively.
The [shared expected contract](../../lean/Expected/QuicElicitContract.lean)
applies the common Section 8 requirements to fetched execution on each ISA.

Every admitted execution returns status zero and updates exactly the eight
flags bytes. It preserves every byte outside the word. The initial flags are
declared input state and the result depends only on that state. No unrelated
prior bytes or uninitialized stack contents participate. All admitted
executions retire three modeled instructions on x86-64 and five each on ARM64
and RV64GC. There are no allocations, nested calls, synchronization
operations, OS effects, callbacks, retention, transfers or pending accesses.
The update is the only effect and there is no reachable nonzero return. The
enclosing packet builders establish commit propagation through their own
paths.

## Entry and runtime premises

| Runtime condition | Who establishes it |
|---|---|
| The live, eight-byte-aligned flags field has an independently established, non-wrapping readable and writable extent of eight bytes. The word is separate from code, constants, the caller continuation and any active return slot. | The caller and its packet-allocation, sizing and memory-permission contracts. |
| The caller owns the packet and lends the flags exclusively for the call. Shared access is serialized. Leases cover native threads, callbacks, DMA and aliases in the same backing memory. | The caller, allocator and scheduler. The leaf performs an ordinary read-modify-write. |
| The platform's core ABI supplies RDI, x0 or a0 as the flags pointer. x86-64 has a clear direction flag, entry RSP modulo 16 equal to 8, and a readable, initialized canonical stack return slot. ARM64 and RV64GC supply a 16-byte-aligned stack and a valid continuation in LR or ra. | The core caller and the platform stack contract. The same internal convention applies to PE and Mach-O. |
| ELF loads at its linked VAs. PE and Mach-O load under an admitted common page-aligned slide. Entry, call and continuation bytes are intact and executable at the mapped positions and the actual direct call reaches the leaf. | Runtime loader and binding environment. The linked check establishes the file-backed positions, displacement, continuation instruction and relocation separation. The Lean contract preserves the direct target equation under the admitted slide. |
| RV64GC runs in Linux user mode with the pinned ISA configuration, stable translation and ordinary RAM. The load and store resolve to the same physical flags word. The protected physical footprint includes executable code, the call and continuation, and translation structures, and is separate from the physical flags write. | The Linux/Sail environment and caller. The model uses scoped ordinary RAM read, fetch and write leases and the protected-footprint transport contract. |
| The reviewed decode, access and retire models describe the executed leaf on the target. | ISA and platform model owners, including the reviewed x86-64 LLVM mapping and the reached Sail handlers. |

The x86-64 leaf reads and writes the same eight-byte word in one unlocked
memory `orq` instruction. It reads the eight-byte return slot and increments
RSP by eight. The theorem preserves all other modeled GPRs except the zero
status register and preserves XMM, MXCSR, MMX, FS/GS bases and DF. ARM64 loads
and stores one eight-byte word, uses x9 as scratch, returns through x30 and
preserves SP, other modeled GPRs, represented vector state and FPSR. RV64GC
loads and stores one eight-byte word, returns through ra and preserves the
represented registers except PC, staged next PC, a0 and t0. ARM64 FPCR and
x86-64 x87 control and status are outside their respective state models.

On RV64GC the flags load reads the entry word after the retire loop sets
the sequential next PC. The caller establishes an ordinary read at that
specific state. Instruction fetches use the protected code footprint
throughout the call. The flags can change when the store retires, so the
contract does not require later loads to return the entry word.

The ARM64 proof uses deterministic modeled fetch, decode and stepping.
The x86-64 proof uses the restricted decoder and reads a frozen view of
the leaf's executable bytes. The [LLVM mapping](../../tests/verification/elicit-x86_64-llvm23.json)
checks independent instruction boundaries, encodings and mnemonics against
the reviewed Lean constructors. RV64GC uses Sail fetch and decode with the
five reached handlers. The two compressed instructions use their proved
integer expansions. At the word-aligned integrated entry, Sail fetches
four bytes at offsets 0, 4, 8 and 12 and two bytes at offset 14. The fetch
at offset 12 includes both compressed instructions. The final return
requires no bytes beyond the linked 16-byte leaf.

## Confidentiality and timing

The target profile, entry, flags and stack addresses, return path and
extents are public. The pre-call flags word and unrelated packet contents
are private. The interface discloses status zero and the complete updated
word. That word reveals exactly the previous bits other than bits 1 and 2.
The code path, data addresses and widths, and retire count are fixed for
equal public coordinates. The caller treats raw scratch registers and
arithmetic condition flags as outside the declared interface outputs, and
controls preparation, invocation timing and use of the returned state.

Equal observed traces imply equal modeled duration under the
[timing contract](../../lean/Expected/QuicPut24Contract.lean). The platform
supplies value-independent costs for reached fetches, ordinary RAM accesses
and instruction retirement under fixed public history, including the memory
read-modify-write, return and any required data-independent timing setup.
Physical leakage and application-level timing are outside that model.

## Current linked registration

The theorem quantifies over the linked entry address. Its registered list fixes
the signed displacement from that entry to each call and the width of the
first continuation instruction. CI extracts this list from the expected Lean
module, checks the symbol in the linked image, decodes the direct targets and
compares every caller, displacement and continuation width. The evidence
records the exact addresses and binary hash per target. The coordinates
below describe an earlier development build.

## Linked development builds

The [linked checker](../../tests/verification/check_elicit_baseline_linked.py)
binds the extracted Lean images to the exact integrated runners from
`99c3dd5aed0950ea16baee24416c7f1e6c0a5e85`. The runner manifest SHA-256 is
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`.
There are 11 direct incoming edges per runner. Two originate in
`quic_frames_out`, five in `quic_app_frames`, three in `quic_stream_out`,
and one in `quic_stream_frame`. The checker compares every decoded call
offset and continuation width with the sealed Lean registration and
compares the encoded displacement with the exact target. It checks the
executable file mapping and relocation separation for the leaf, call and
first continuation instruction. Coordinates are linked VAs, using the
preferred image base on PE.

| Target | Entry | First and last continuation |
|---|---|---|
| Linux x86-64 | `0x243520` | `0x243881`, `0x2445eb` |
| Linux ARM64 | `0x2532f0` | `0x253664`, `0x254468` |
| Linux RV64GC | `0x57830` | `0x57ac2`, `0x584e2` |
| Windows x86-64 | `0x14001ee60` | `0x14001f1c1`, `0x14001ff2b` |
| Windows ARM64 | `0x14001cec0` | `0x14001d234`, `0x14001e038` |
| macOS x86-64 | `0x100014b70` | `0x100014ed1`, `0x100015c3b` |
| macOS ARM64 | `0x100013fd0` | `0x100014344`, `0x100015148` |

| ISA | Image bytes | Image SHA-256 |
|---|---|---|
| x86-64 | 7 | `702f47b76cbaf10e262c67f4f2d925f8526489c34b8d7cefca45413c7f3ee49e` |
| ARM64 | 20 | `7b58eac0955cf60c7ba6e85f06c673866fbc1bfb36a5a69984895b898e604f2f` |
| RV64GC | 16 | `7bd2b56ac60b2e17ec4f8736d88202455df0a844ef1d6cbd95b6f863a626f9b9` |

The binary evidence trusts the reviewed linked checkers, pinned LLVM tools,
and Mach-O dyld-table decoding. The full sealed replay manifest records
every checked call and continuation encoding. Static incoming-edge checks
do not establish the layout, lifetime, register setup or application-level
premises in the caller.

## Vectors

Eight boundary vectors passed in the Lean reference and in a standalone
harness against `quic.o` from the integrated build on Linux x86-64, ARM64,
RV64GC and macOS ARM64. The harness checks status, marking and preservation of adjacent
words. The Linux integrated runners passed the four existing vector bundles,
twelve scenarios, and ABI and stack checks. Linux x86-64 ran natively and
Linux ARM64 and RV64GC under QEMU. The exact macOS ARM64 integrated runner
passed the same runner suites natively. macOS x86-64 and both Windows
profiles have static development checks.

## Replay and checked status

The candidate-free expected source is sealed at
`55b9978e4a740d3fd68d759bb98cc2734ee2598b` with source archive SHA-256
`d623e4f5ed8fe61d9f0526516f32f49ab9a4f5c17940f6eb82b9fbc858429606`.
The [replay driver](../../tests/verification/check_elicit_baseline.py) uses
external expected olean archives built from that source and the shared
pinned Put24 ISA roots. The definition-only `Proofs.Baseline` olean
reproduced from the sealed source is byte-identical in all three roots,
with SHA-256 `f23283aa6df1220a142cd0c63f94a265b09ddc00a4252816e9a3285cf1eaadd9`.

| ISA | Expected-only olean archive SHA-256 |
|---|---|
| ARM64 | `8432a93e10517358e2a79ef6b4847a4e15b448a0bbaed4d2a81d3f70c5140eb2` |
| x86-64 | `354b6aaeee661b30f82dee11333327ec44ea275749e32566d7f87a47c46bb4a1` |
| RV64GC | `8f33f3d4d0a843108730b2183db1d0def57e0ee0e1c5690e58f8ab3a1d6259bb` |

The independently sealed replay manifest has SHA-256
`c3ecf61f465983c013ab5f8d43211ebe8239651168b184ebe833217c308afce0`.

Lean 4.29.1 checked all seven theorem providers against the exact sealed
expected propositions. Each axiom audit reported only `propext`,
`Quot.sound` and `Classical.choice`. Fresh `leanchecker` replay passed
for all three ISA modules. The replay log SHA-256 is
`d3f38687232025c93d69d98bebaa7454e14a52bfc3d061e02965665aa17c6cbb`.

The Section 8 checked marks remain open pending official CI statement,
kernel and artifact validation, runtime loader and binding correspondence,
proofs of the enclosing paths and their entry premises, and validation of
the restricted x86 decoder and Sail dispatcher against native execution.
