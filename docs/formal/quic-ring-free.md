# `quic_ring_free` development verification

## Registered Section 8 baseline

The [recovery contract](../reference/recovery.md#function-quic_ring_free)
registers proof ID `equal` for the seven core profiles. The local [Lean
reference](../../lean/Reference/QuicRingFree.lean) compares the two ring fields
as unsigned 64-bit values. The result is 1 when the occupied count is below
capacity, and 0 otherwise. All field values are admissible, including a count
equal to or larger than capacity, zero capacity, and values with bit 63 set.
RFC 9002 specifies loss recovery. The sent-packet ring and its capacity rule
are local storage requirements.

| ISA | Target profiles | Expected module | Candidate module |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [Expected.QuicRingFreeX86Baseline](../../lean/Expected/QuicRingFreeX86Baseline.lean) | [Proofs.QuicRingFreeX86Baseline](../../lean/Proofs/QuicRingFreeX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [Expected.QuicRingFreeARM64Baseline](../../lean/Expected/QuicRingFreeARM64Baseline.lean) | [Proofs.QuicRingFreeARM64Baseline](../../lean/Proofs/QuicRingFreeARM64Baseline.lean) |
| RV64GC | Linux | [Expected.QuicRingFreeRVBaseline](../../lean/Expected/QuicRingFreeRVBaseline.lean) | [Proofs.QuicRingFreeRVBaseline](../../lean/Proofs/QuicRingFreeRVBaseline.lean) |

In namespaces `Quic.RingFree.X86_64`, `Quic.RingFree.ARM64` and
`Quic.RingFree.RISCV64`, the theorem names are `linux_equal`,
`windows_equal` and `macos_equal` on the registered profiles. They prove
`LinuxExpected`, `WindowsExpected` and `MacosExpected`, respectively.
The [expected contract](../../lean/Expected/QuicRingFreeContract.lean) uses the
common Section 8 requirements over each ISA's fetched execution relation.

Every admitted execution retires seven modeled instructions, returns status
0, and preserves memory except for the exact little-endian result word.
Consequently there is no capacity failure or failed execution to roll back.
No prior output or unrelated connection byte participates in the result.
Only the two declared input words and, on x86-64, the return slot are read.
The complete access order and ISA-specific instruction fetch widths are in the
expected contract. The function uses eight bytes of stack for the x86-64
caller return slot and zero bytes on ARM64 and RV64GC. There are no nested
calls, OS operations, callbacks, ownership transfers, pending accesses,
queued effects, or additional synchronization in the covered leaf.

## Entry and runtime premises

| Runtime condition | Who establishes it |
|---|---|
| Readable, immutable, 8-byte-aligned connection covering at least 2224 bytes and an exclusive writable 8-byte-aligned output covering 8 bytes. The two extents are independently supplied and cannot wrap. The output is separate from the input, code, call and continuation bytes, and the live return slot. | The caller and its sizing, memory permissions, and buffer ownership obligations. |
| Normal core ABI entry uses x0/x1, rdi/rsi, or a0/a1 for the two argument pointers. The link register or canonical x86 return slot holds the decoded continuation. ARM64 and RV64GC have a 16-byte-aligned stack, and x86-64 uses entry RSP modulo 16 equal to 8 and a clear direction flag. | The internal caller and the platform supplying protected stack and executable continuation memory. |
| Fixed ELF mapping or common PE/Mach-O slide, instruction permissions, correct entry and call bytes, and intact continuation bytes. | The runtime loader and the calling environment. The static checker establishes the file-backed locations, target displacement and protected relocation ranges. The expected statement proves that the direct-call target equation is preserved under the admitted slide. |
| Stable ordinary memory and leases across concurrent invocations, DMA, callbacks, and aliases. Shared input remains immutable while each output is exclusively writable until return. | The caller, allocator and scheduler. They establish disjointness in the common backing address space, including physical synonyms. |
| RV64GC user privilege, pinned ISA configuration, stable translation and the ordinary-RAM platform contracts. The output physical footprint excludes the input, executable code and padding, and translation structures. | The Linux/Sail platform and caller. The protected footprint and scoped read, fetch and write leases are explicit model premises. |
| The ISA observations and reached instruction semantics match the running target. | The model and platform owners, including the x86 LLVM-to-constructor mapping and the RV64GC restricted executor and compressed expansions. |

The ARM64 proof uses the modeled instruction fetch and decode relation. The
x86-64 proof uses a frozen image view in the restricted fetch/decode helper.
The [LLVM mapping](../../tests/verification/ring_free-x86_64-llvm23.json)
checks the independent decoder's boundaries, encodings and mnemonics against
the reviewed Lean constructors. This pure image view supports the instruction
fetch trace at decoded instruction widths. RV64GC uses Sail fetch and decode
with a scoped dispatcher. The aligned four-byte fetch at the compressed
return at entry plus 20 covers the return and two following bytes. The
integrated runner has a four-byte NOP beginning at entry plus 22. The model
checks the trailing halfword `0x0013`, and the footprint includes those two
bytes.

## Confidentiality and timing

Entry and buffer addresses, stack and continuation addresses, the platform
profile, and the declared extents are public. The two ring fields, previous
output bytes, and unrelated private connection bytes are secret. Permitted
observable data produced by the leaf are status 0 and the complete
eight-byte Boolean result. Raw ISA states also contain private intermediates
in the declared clobbers, including ARM64 NZCV and scratch registers.
The caller treats those clobbers as private and avoids exposing them as
interface outputs. The caller controls preparation, invocation timing and
use of the disclosed Boolean after return.

The fetched architectural trace and retire count are fixed for equal public
coordinates. Under the [timing contract](../../lean/Expected/QuicPut24Contract.lean),
the platform supplies value-independent costs for reached fetches, reads,
writes and instruction retirement under fixed public history, including the
return and any required data-independent timing configuration. Equal traces
give equal modeled duration under that contract. Physical leakage and
application-level timing are outside this model.

## Current CI binding

The x86-64 call in `quic_may_elicit` is followed by the four-byte
`mov rdi, [rsp]` encoded as `48 8b 3c 24`. The current entry obligation
protects the full nine bytes of call and continuation. The linked checker
validates that instruction on all three systems. The historical addresses
below belong to the earlier build.

## Linked development builds

The [linked checker](../../tests/verification/check_ring_free_baseline_linked.py)
binds the extracted Lean images to integrated development runners from
`d996f0136439907653a95d1568437bc291274cee`. The runner manifest SHA-256 is
`b7f70c32384fd9aaf0793bce4dda59e66247e548014aa2893249b67324dc55e1`.
Every profile has one decoded direct incoming edge from `quic_may_elicit`.
The checker verifies the encoded signed displacement and the first
continuation instruction, and protects the entry, call and continuation from
overlapping relocation writes. Coordinates are linked VAs, including the PE
preferred image base.

| Target | Entry | Call | Continuation |
|---|---|---|---|
| Linux x86-64 | `0x23f000` | `0x2432d9` | `0x2432de` |
| Linux ARM64 | `0x24ed80` | `0x253118` | `0x25311c` |
| Linux RV64GC | `0x53c40` | `0x576b2` | `0x576b6` |
| Windows x86-64 | `0x14001a980` | `0x14001ec59` | `0x14001ec5e` |
| Windows ARM64 | `0x140018950` | `0x14001cce8` | `0x14001ccec` |
| macOS x86-64 | `0x100010690` | `0x100014969` | `0x10001496e` |
| macOS ARM64 | `0x10000fa60` | `0x100013df8` | `0x100013dfc` |

| ISA | Symbol bytes | Checked fetch image bytes | Fetch image SHA-256 |
|---|---:|---:|---|
| x86-64 | 26 | 26 | `6fb1e16b0d8c20978d17fbfa17d88e132434168117f1592f0ded1ca0aa07bea9` |
| ARM64 | 28 | 28 | `6e5c3527ad5c302a05fb18205ecd873769f00329cc8bd4a02195b85d0ca097ee` |
| RV64GC | 22 | 24 | `34333c397464887f78bf3cda74062c8bc5388c1a8864531a34a288ca3749be93` |

## Vectors

All seven boundary vectors passed in the Lean reference and in a standalone
harness linked to `quic.o` from the integrated build on Linux x86-64, ARM64
and RV64GC. The vectors include zero capacity, equal and over-capacity
counts, and unsigned high-bit comparisons. The integrated Linux runners
also passed the existing four vector bundles, twelve scenarios, and the
runner's ABI and stack checks. Linux x86-64 ran natively and Linux ARM64
and RV64GC ran under QEMU. The macOS ARM64 integrated runner passed the
same suites natively. macOS x86-64 and both Windows profiles have static
linked checks for this evidence run.

## Replay and checked status

The proof-free expected source is sealed at
`f653f4811c1a915b9c741d24d1fb2578faa526aa` with source archive SHA-256
`ad5e63f80302b0c39ce2ec5c428cf6667b7a6770d201401c3e7061cc48e3b0c4`.
The [replay driver](../../tests/verification/check_ring_free_baseline.py) uses
the external candidate-free expected olean archives and shared Put24 ISA
roots. All three roots contain the same definition-only `Proofs.Baseline`
olean, reproduced from the sealed source as
`f23283aa6df1220a142cd0c63f94a265b09ddc00a4252816e9a3285cf1eaadd9`.
The external expected-only archive hashes are recorded below.

| ISA | Expected-only olean archive SHA-256 |
|---|---|
| ARM64 | `a78dd0d12f7d8013338dc863852b730e8d2e0b99dbd290a5f7e770bc9ebc7656` |
| x86-64 | `09213db91c31dacdac1f184c51deb140779f1f7a712f01bccdf2576abd415e44` |
| RV64GC | `b3851743dd1603b9f8058021142ffb5f2b59851a6b0c4987544a02d0c800a9c6` |

The replay manifest SHA-256 is
`192a1c246be4d42fc29feeca0dddbfcd2afcd277624d7b0318e3414fa6214e27`.

Lean 4.29.1 checked all seven theorem providers and their exact sealed types.
Every axiom audit reported `propext`, `Quot.sound` and `Classical.choice`.
Fresh `leanchecker` replay passed for the three ISA modules. The sealed
replay log SHA-256 is
`e0f3938e0560716fe98abb4399d00e270d3ec744de5f01b7ddd9f36ddad3cc32`.

The checked marks remain open pending official CI statement, kernel and
artifact validation, runtime loader and binding evidence, a caller proof
establishing the stated entry premises and enclosing-path claims, and the
ISA-observation correspondence for the restricted x86 decoder and Sail
dispatcher. The development artifacts cover the leaf with its explicitly
declared entry and platform conditions.
