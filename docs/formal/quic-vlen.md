# `quic_vlen` development baseline

The [function contract](../reference/node.md#function-quic_vlen) registers proof
ID `equal` for the L0 core leaf, from entry through return to the caller's
continuation. The [requirements](../../lean/Expected/QuicVlenContract.lean)
apply the shared baseline to the target models and the [reference](../../lean/Reference/QuicVlen.lean).
The reference uses the shortest RFC 9000 varint width from ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

| Target | Boundary | Theorem suffix under `Quic.Vlen` | Expected statement |
|---|---|---|---|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicVlenX86Baseline.lean) |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicVlenX86Baseline.lean) |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicVlenX86Baseline.lean) |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicVlenARM64Baseline.lean) |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicVlenARM64Baseline.lean) |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicVlenARM64Baseline.lean) |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicVlenRVBaseline.lean) |

The leaf loads the eight-byte input and writes the complete width word in
little-endian order, including all seven zero high bytes. It returns status 0
for every admitted input, regardless of the prior output bytes. The exact
memory update preserves all other bytes. The x86-64 return also reads the
eight-byte return slot. The leaf has zero scratch capacity and performs no
nested calls, allocation, transfers, synchronization or pending work. Its
deterministic retirement proves progress to the original continuation.

| ISA | Instructions for widths 1, 2, 4, 8 | Stack footprint | Fetch image |
|---|---|---:|---:|
| x86-64 | 7, 10, 13, 14 | 8 bytes | 53 bytes |
| ARM64 | 8, 11, 13, 14 | 0 bytes | 76 bytes |
| RV64GC | 8, 10, 11, 12 | 0 bytes | 48 bytes |

## Entry and runtime premises

| Premise | Who establishes it |
|---|---|
| The input is an aligned readable eight-byte little-endian word below 2^62. The output is independently writable, aligned and eight bytes. Both extents are nonwrapping. The output is disjoint from the input, executable bytes and return storage, including physical aliases. | Core callers own their aligned stack slots and supply the valid varint value. The sole current caller, `quic_tp_int`, supplies the integer transport parameter value. The OS and runtime supply memory mappings and permissions. |
| Input, code and continuation bytes stay stable. Each output is exclusively writable for the call. Any concurrent invocations, callbacks, remapping or DMA respect those leases in the backing address space. | The caller, allocator, scheduler and platform. Publication and ordering outside the leaf belong to the enclosing caller. |
| x86-64 has RDI and RSI arguments, RSP at 8 modulo 16, a readable saved return pointer, and canonical reached code and return addresses. The model return restores RSP and preserves the other general registers apart from RAX and RDX, together with FS/GS bases, SIMD/MMX state, MXCSR and DF. | The core caller and platform establish the x86-64 core ABI and target address conditions. |
| ARM64 has x0 and x1 arguments, 16-byte-aligned SP and aligned executable words and return address. The return preserves SP and the general registers other than x0, x2 and x3. NZCV may change. | The core caller and the loader establish the ARM64 core ABI and executable mapping. |
| RV64GC has a0 and a1 arguments, a 16-byte-aligned stack, a word-aligned entry, a halfword-aligned continuation and user mode without landing-pad checking. The return preserves the modeled registers other than PC, nextPC, a0, t0 and t1. Stable ordinary-RAM access grants and a protected physical footprint cover the input, fetched code and translation structures. | The Linux/Sail platform and caller, including the separation of the output physical footprint from the protected storage. |
| The loaded bytes, call displacement, and continuation correspond to the pinned runner with fixed ELF coordinates or a common nonwrapping PE or Mach-O slide. | The loader and calling environment. A static check identifies and protects the file-backed regions. The [load theorem](../../lean/Proofs/QuicPut24Contract.lean) preserves the direct-call target under the admitted slide. |

The x86 proof executes the scoped decoder on a pure image view of x86lean
memory and proves that the store leaves that image intact. The [LLVM mapping](../../tests/verification/vlen-x86_64-llvm23.json)
ties the decoded instruction boundaries, bytes and assembly to reviewed Lean
constructors. ARM64 uses the pinned fetched decoder and evaluator. RV64GC
uses Sail fetch and retirement with the scoped integer dispatcher. Its
compressed cases use the expansions to Sail base-instruction handlers.
The observed retired PCs and reviewed instruction forms identify the access
footprints. The ISA models, extraction and decoding tools, and correspondence
to the running targets remain in the trust boundary.

On the linked RV64 entry, aligned compressed instructions can read an entire
four-byte granule inside the symbol. Full-width instructions at offsets 14,
18 and 22 each read two halfwords. All four paths reach the compressed return
at offset 46, which is halfword-aligned and reads only bytes 46 and 47. The
next symbol's bytes are outside the fetched footprint.

## Confidentiality and timing

The target profile, entry and argument addresses, stack and return
coordinates, declared extents, and selected width are public. The input
value beyond its width class and prior output bytes are private. The
returned status and output word disclose the width and fixed success status.
Arithmetic flags and declared clobbers may contain private intermediates.
The caller controls preparation, invocation timing, and use of the output
and clobbers.

For equal public coordinates and width, the proof identifies the same
architectural path and the specified fetch and data footprints. The timing
model assigns value-independent costs to these events and retirement under
fixed public machine history. The environment supplies that correspondence,
including any required target timing configuration. Caches, speculation,
physical timing and concurrent execution require separate evidence.

## Linked development runners

The linked source was `99c3dd5aed0950ea16baee24416c7f1e6c0a5e85`.
The runner manifest at `trusted/artifacts-99c3dd5/runners.json` has SHA-256
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`.
The [linked checker](../../tests/verification/check_vlen_baseline_linked.py)
checks the full leaf image, the direct incoming calls, their signed
displacements and the first continuation instructions. It requires unique
file-backed executable locations and rejects overlapping writable mappings
and relocations. Calls are shown in linked virtual coordinates, including
the PE preferred image base. The table records the historical runner above.
The current STREAM writer obtains both widths from `quic_vput` while staging
its header. The linked checker therefore requires exactly one incoming
edge from `quic_tp_int` and no STREAM edges.

| Target | Entry | Transport parameter call → continuation | Stream ID call → continuation | Stream offset call → continuation |
|---|---|---|---|---|
| Linux x86-64 | `0x237f60` | `0x23b294 → 0x23b299` | `0x244446 → 0x24444b` | `0x24445f → 0x244464` |
| Windows x86-64 | `0x1400138a0` | `0x140016bd4 → 0x140016bd9` | `0x14001fd86 → 0x14001fd8b` | `0x14001fd9f → 0x14001fda4` |
| macOS x86-64 | `0x1000095b0` | `0x10000c8e4 → 0x10000c8e9` | `0x100015a96 → 0x100015a9b` | `0x100015aaf → 0x100015ab4` |
| Linux ARM64 | `0x2480b0` | `0x24b46c → 0x24b470` | `0x254304 → 0x254308` | `0x254314 → 0x254318` |
| Windows ARM64 | `0x140011c80` | `0x14001503c → 0x140015040` | `0x14001ded4 → 0x14001ded8` | `0x14001dee4 → 0x14001dee8` |
| macOS ARM64 | `0x100008d90` | `0x10000c14c → 0x10000c150` | `0x100014fe4 → 0x100014fe8` | `0x100014ff4 → 0x100014ff8` |
| Linux RV64GC | `0x4e170` | `0x50ef6 → 0x50efa` | `0x58406 → 0x5840a` | `0x58410 → 0x58414` |

| ISA | Fetch image SHA-256 |
|---|---|
| x86-64 | `5e34c3d38e2e56ad8420e1f9f0e3979615d63c7c4506ad8b30d5fa708fec9dec` |
| ARM64 | `2a91f02f9f749499465b6199feff1a5d51400386a4d88b2ac32bb1dd0f61087d` |
| RV64GC | `d6502ee0914348f7ed16e4b34f2f7c800057742e35d448ab03f7796c7690615a` |

## Replay and vectors

The independent candidate-free archive at
`trusted/vlen-baseline-expected-64f4496/source.tar` freezes expected source
commit `64f4496b88366d9ceb1b430e0621f537ceb38b1a` with SHA-256
`85c2788a535703461a4fa2dd75c88430edc87aca0d7388f23d5335e89e9e607f`.
Lean 4.29.1 compiled the expected trees with the matching shared ISA imports
from the Put24 seals and the ETHLIB Varint companions from the Vput2 seal.

| Expected archive | SHA-256 |
|---|---|
| `arm64-expected-oleans.tar.gz` | `d002bb980a570d27fb828514caf1c69836d3b8faf5db3163b91954b0e5e1c81f` |
| `riscv64-expected-oleans.tar.gz` | `65c70dba8702b26607b18ca2e3e64a261105611ac5c4a893baeaa56ddcfa45b4` |
| `x86_64-expected-oleans.tar.gz` | `7c58be1f6936c9c465ea1c71d12e371584f539570d5c4916ec5823291e97f515` |

The [replay driver](../../tests/verification/check_vlen_baseline.py) uses the
sealed `replay-684485a.json` manifest with SHA-256
`684485a569c0fe0e3c02c7309f53a359d2b2422d48fa2e3a6301bfed11a5d4c0`.
Lean checked the seven theorem providers against their exact expected types.
Each audit found only `propext`, `Quot.sound` and `Classical.choice`. Fresh
`leanchecker` replay passed for all three ISA modules.

The standalone width-boundary harnesses passed for all three Linux objects
from the integrated build. They cover zero, the neighbors around each of the
three thresholds, the maximum valid input, zero status, unchanged input and
untouched guard words around the output. Linux x86-64 ran natively and ARM64
and RV64GC ran under QEMU. The integrated Linux runners and macOS ARM64 runner
passed all 1,843 vectors and 12 scenarios, with matching scenario digests
and packet counts. The runner's ABI and stack checks passed. The macOS x86-64 and Windows profiles have static checks in
this evidence run.

Section 8 checked marks remain open pending official CI statement, axiom,
kernel and release-artifact validation. Runtime loading, the caller proofs
that establish every entry premise at the current call site, enclosing-path and
concurrency claims, and correspondence to physical timing remain outside
the demonstrated leaf boundary.
