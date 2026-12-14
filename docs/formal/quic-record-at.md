# `quic_record_at` development verification

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds. There are five current call sites. The callers are `quic_record_sent`, `quic_drop_space_records`, `quic_on_ack` twice and `quic_detect_loss`.

## Registered Section 8 baseline

The [recovery contract](../reference/recovery.md#function-quic_record_at)
registers proof ID `equal` for seven core profiles. The leaf maps a logical
sent-packet index to the location of an existing slot or a reserved append
slot. The [Lean reference](../../lean/Reference/QuicRecordAt.lean) uses
`base + 128 * ((head + index) % capacity)` and each profile returns status
zero. The four logical input words occupy 32 bytes. The actual ABI supplies
a connection pointer for the three adjacent metadata fields, a separate
index pointer and an aligned eight-byte output pointer.

The pinned ETHLIB revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`
supplies the [little-endian byte layout](../../lean/Imports/ethlib/EthLib/Base/ByteOrder.lean).
The repository-specific modulo, layout and reservation rules follow the
recovery contract. RFC 9002 Appendix A.1 describes the corresponding
sent-packet tracking. [RFC 9002 Appendix A.1](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.1).

| ISA | Profiles | Expected statements | Proof providers |
|---|---|---|---|
| x86-64 | Linux, Windows, macOS | [QuicRecordAtX86Baseline](../../lean/Expected/QuicRecordAtX86Baseline.lean) | [QuicRecordAtX86Baseline](../../lean/Proofs/QuicRecordAtX86Baseline.lean) |
| ARM64 | Linux, Windows, macOS | [QuicRecordAtARM64Baseline](../../lean/Expected/QuicRecordAtARM64Baseline.lean) | [QuicRecordAtARM64Baseline](../../lean/Proofs/QuicRecordAtARM64Baseline.lean) |
| RV64GC | Linux | [QuicRecordAtRVBaseline](../../lean/Expected/QuicRecordAtRVBaseline.lean) | [QuicRecordAtRVBaseline](../../lean/Proofs/QuicRecordAtRVBaseline.lean) |

The baseline applies the [shared expected contract](../../lean/Expected/QuicRecordAtContract.lean)
to fetched executions. It reuses checked Nat and bit-vector arithmetic for
the unsigned carry or comparison and conditional subtraction. The arithmetic
uses at most one wrap because head and index are both below capacity.
The output is independent of prior output bytes and every byte outside the
output word is preserved. The store is synchronous, and there are no
allocations, releases, transfers, callbacks, OS calls, pending operations
or synchronization instructions. The enclosing path is responsible for
commit propagation and for consuming the offset within the allocated state.

## Entry and runtime premises

| Runtime condition | Who establishes it |
|---|---|
| The 8-byte-aligned connection has an independent readable extent of 2216 bytes. It contains the aligned state-relative base, capacity and head at offsets `0x890`, `0x898` and `0x8a0`. The index and output each have an independent eight-byte aligned extent. | The caller and connection, stack, and memory-permission contracts. |
| Capacity is positive and at most 131071. Head and index are below capacity, the ring base is aligned, and the full ring fits without overflow inside the accessible state allocation. | The allocator and caller. Buddy rounding yields at most 131071 actual records when the largest supported configuration requests 65536. |
| A scan supplies an index below the current live count. An append supplies the live count as the index after reserving space and while the count is below capacity. | The caller's scan, or the append path through `quic_may_elicit` and `quic_ring_free`. |
| The output is disjoint from inputs, executable bytes, the continuation and the return slot. The caller keeps inputs live and immutable and exclusively lends the output through return, including through aliases, pending operations, callbacks, native threads and DMA. | The caller, allocator and scheduler. The leaf performs ordinary RAM loads and one ordinary RAM store. |
| Core ABI registers carry the three pointers. x86-64 starts with clear DF, RSP modulo 16 equal to 8 and the canonical continuation in the readable return slot. ARM64 and RV64GC start with a 16-byte-aligned stack and the continuation in LR or ra. | The caller and core ABI, including the core convention on PE and Mach-O. |
| ELF loads at the linked VAs. PE and Mach-O admit a common page-aligned slide without wrap. The leaf, selected call and first continuation bytes are intact and executable. | The loader and binding environment. File mapping and relocation separation are checked, and Lean proves that the direct displacement survives a common slide. |
| RV64GC executes in Linux user mode with the pinned ISA configuration, stable translation and ordinary RAM. The output's physical word is separate from the protected physical footprint for input, code, fetch padding and translation structures. | The platform, caller and scoped Sail ordinary-RAM assumptions, including physical aliases. |
| Reached ISA fetch, decode and execution models describe the actual instructions. | The ISA model and platform owners, including the reviewed x86-64 LLVM mapping and the reached Sail dispatcher. |

The leaf retires 10 instructions on x86-64, 12 on ARM64 and 15 on RV64GC.
x86-64 reads the eight-byte return slot and advances RSP by eight, and the
other targets use the link register without stack access. The x86-64 model
preserves its nonvolatile registers and modeled ambient controls. ARM64
preserves SP, modeled vector and system state, and all modeled GPRs other
than x0, x3 and x4. RV64GC preserves represented registers other than PC,
staged next PC, a0 and a3–a6. The word-aligned RV64GC leaf is 42 bytes
long. The final compressed return fetch spans offsets 40–43 and includes
the two linked padding bytes `13 00`. Other RV fetches use the reached
four-byte granules or two-byte halfwords recorded in the expected contract.

## Confidentiality and timing

Profile, entry, input and output addresses, stack and continuation are public.
The four input values and unrelated state are private. The status and the
complete eight-byte offset are permitted disclosures. For equal public
coordinates the retired PCs, addresses, access widths and instruction counts
are equal. The caller owns invocation timing and use of the disclosed result.

The [timing model](../../lean/Expected/QuicPut24Contract.lean) assumes
value-independent costs for the reached fetch, data access and retirement
events under equal public machine histories. Any use of ARM64 DIT is an
environment premise. Physical timing, speculation and cache properties
remain outside the architectural trace result.

## Linked development builds

The [linked checker](../../tests/verification/check_record_at_baseline_linked.py)
verifies the pinned runners from assembly commit
`99c3dd5aed0950ea16baee24416c7f1e6c0a5e85` using manifest SHA-256
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`.
It verifies executable, file-backed mappings without overlapping relocations
for the leaf, terminal padding, calls and continuations. It checks each call's
actual encoded displacement and matches the first continuation's exact bytes.
The six callers are `quic_record_sent`, `quic_ring_tidy`,
`quic_drop_space_records`, `quic_on_ack`, `quic_detect_loss` and
`quic_crypto_unacked`. Their checked entry-relative offsets, in that order,
are recorded below.

| ISA | Call offsets | Continuation size |
|---|---|---:|
| x86-64 | `0x6e`, `0x24e`, `0x2d2`, `0x5c2`, `0x8e1`, `0xd44` | 5 |
| ARM64 | `0x78`, `0x238`, `0x2d4`, `0x628`, `0x8cc`, `0xdb4` | 4 |
| RV64GC | `0x68`, `0x242`, `0x2e6`, `0x5e2`, `0x84a`, `0xc42` | 2 |

| Profile | Linked entry | Calls and continuations | Focused and integrated vectors |
|---|---:|---:|---|
| Linux x86-64 | `0x23f160` | 6 | Pass |
| Linux ARM64 | `0x24ee80` | 6 | Pass via QEMU |
| Linux RV64GC | `0x53d30` | 6 | Pass via QEMU |
| Windows x86-64 | `0x14001aaa0` | 6 | Runtime unavailable |
| Windows ARM64 | `0x140018a50` | 6 | Runtime unavailable |
| macOS x86-64 | `0x1000107b0` | 6 | Runtime unavailable |
| macOS ARM64 | `0x10000fb60` | 6 | Pass |

| ISA | Leaf image bytes | SHA-256 |
|---|---:|---|
| x86-64 | 41 | `9367e228b26230e0ec4c99f134ac31630815bcdde2be2d6eeb347cb8e049890a` |
| ARM64 | 48 | `d204aa340d3aac47b64045b04ecfb2e57370c5bd4d565825eb5ae19119965882` |
| RV64GC | 42 | `7d0d629c8d34f50ab613593af130a192878f56b8a5d800c96ac6e25f87265019` |

The focused vectors check the smallest and largest capacities, the boundary
between wrapped and unwrapped slots, the reserved append index, status,
adjacent output sentinels and unchanged input words. On all four runnable
profiles the integrated runner passed four vector bundles, twelve scenarios
and the ABI and stack checks. The [x86-64 LLVM mapping](../../tests/verification/record-at-x86_64-llvm23.json)
binds the ELF leaf's decoded instructions and bytes to the reviewed model
constructors.

## Replay and checked status

The candidate-free expected source commit is
`7d7cbc27b930a61c4aa03375af21d7ec2d42bcd1`, with archive SHA-256
`250da6a3e536e816f26191d4d3cef351770edae7133a38b1bf19f8fa93cc3f65`.
The [replay driver](../../tests/verification/check_record_at_baseline.py)
uses the independent expected-only archives and pinned Put24 ISA roots.
ETHLIB's ByteOrder object was rebuilt from the sealed source and matched the
prior scoped ByteOrder artifact. Its matching compiled companions are
included in the new archives.

| ISA | Expected-only OLean archive SHA-256 |
|---|---|
| ARM64 | `fce2a18270a9c305eaa347e36e24b9c14063e928f236b27a79cdcdba7a5dec82` |
| x86-64 | `5832002ac139d7771ea5692d2240cd7f42290087646683be89f89c400f2ee03a` |
| RV64GC | `ae2dd97c955c34f1927fe56ba45192cd871c81078b5ac0eff49dd703efd03525` |

The independently sealed replay manifest SHA-256 is
`4070fbb3a3e2ea5b76cfe2caea00de3de7afd4d0ce1cd8911d708117a91e2ab8`.

Lean 4.29.1 matched all seven theorem declarations and providers against
the sealed expected statements. Each axiom audit reported only `propext`,
`Quot.sound` and `Classical.choice`. Fresh `leanchecker` replay passed on
all three ISA modules. The replay log SHA-256 is
`3ff4c19793e850a7d9751cb4d0c4a41e5861b8cbfa7395b57963f39ad2c351e8`.

The Section 8 checked mark remains open pending official CI statement,
kernel and artifact registration, runtime loader correspondence, checked
composition with the enclosing callers and native correspondence of the
restricted ISA decoding and dispatch models.
