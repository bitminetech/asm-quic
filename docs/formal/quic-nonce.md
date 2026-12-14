# `quic_nonce` development baseline

The [current CI registration](../formal/ci-verification.md#registered-targets) binds each proof to the linked executable for that run. Addresses, counts and seals from earlier development runners below describe only those builds.

The [packet protection contract](../reference/packet-protection.md#function-quic_nonce)
registers proof ID `equal` for the L0 core leaf from entry through return to
the caller's continuation. The [requirements](../../lean/Expected/QuicNonceContract.lean)
apply the shared baseline to the [reference](../../lean/Reference/QuicNonce.lean)
and the fetched machine models. The reference uses the nonce formula and
packet-number subtype from ETHLIB `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.
The checked bridge covers protocol packet numbers below 2^62. The ABI
accepts the entire unsigned 64-bit range and the result proof covers all 16
output bytes, including the four initialized zero padding bytes. The
[scoped model record](../models/quic-nonce.md) describes the source extraction
and the original fetched execution proofs.

| Target | Boundary | Theorem suffix under `Quic.Nonce` | Expected statement |
|---|---|---|---|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicNonceX86Baseline.lean) |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicNonceX86Baseline.lean) |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicNonceX86Baseline.lean) |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicNonceARM64Baseline.lean) |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicNonceARM64Baseline.lean) |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicNonceARM64Baseline.lean) |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicNonceRVBaseline.lean) |

Every admitted execution returns zero and writes the same nonce for the
same IV and packet number regardless of previous output contents. It
preserves every byte outside its output. The leaf borrows its arguments for
the duration of the call. It has zero scratch capacity and performs no
nested calls, allocation, transfer, synchronization, OS operations, or
deferred work. The fixed path reaches the caller continuation without a
failure status or an external commit.

| ISA | Retired instructions | Fetch accesses | Fetch image | Stack footprint |
|---|---:|---:|---:|---:|
| x86-64 | 14 | 14 | 46 bytes | 8 bytes |
| ARM64 | 12 | 12 | 48 bytes | 0 bytes |
| RV64GC | 82 | 125 | 60 bytes | 0 bytes |

The three input reads cover IV bytes 16–27 of `PacketKeys` and the
eight-byte little-endian packet number. The x86-64 return reads the saved
return address. RV64GC performs three initial stores and then eight
iterations, each reading and rewriting an output byte initialized within
the call. Its branch depends on the fixed loop counter. Compressed
instructions at word-aligned addresses fetch four bytes, and 32-bit
instructions at halfword-aligned addresses fetch two separate halfwords.
The compressed return at offset 56 reads bytes 56–59. Bytes 58–59 are the
first halfword of the following linked NOP.

## Entry and runtime premises

| Premise | Who establishes it |
|---|---|
| The independently accessible `PacketKeys`, packet number, and nonce destination extents are 48, 8, and 16 bytes, aligned to eight bytes and nonwrapping. The inputs are readable and the output is writable and disjoint from both inputs, fetched code, caller call and continuation bytes, and any return storage. | The `quic_seal` and `quic_open` core callers supply valid storage. The loader and platform establish executable mapping and permissions. |
| Inputs and code stay stable, and the caller owns exclusive output access throughout the call. Concurrent invocations, callbacks, remapping, and DMA respect those leases including aliases in the backing address space. The caller orders any later use or publication. | The caller, allocator, scheduler and platform. |
| x86-64 uses RDI, RSI and RDX for the pointers, RSP at 8 modulo 16, direction flag clear, and a readable canonical return address at RSP. The modeled return restores RSP and preserves the core nonvolatile registers, SIMD/MMX state, MXCSR, FS/GS bases and DF. | The core caller and the platform establish the internal ABI and the reached addresses. |
| ARM64 uses x0, x1 and x2 for the pointers, 16-byte-aligned SP and aligned executable words and link address. The modeled path preserves SP, PSTATE, the core nonvolatile registers, and vector registers. | The core caller and loader establish the ABI and executable mapping. |
| RV64GC uses a0, a1 and a2 for the pointers, a 16-byte-aligned stack, a word-aligned symbol and a halfword-aligned continuation. The recorded Sail feature profile admits the compressed instructions in user mode. Ordinary-RAM grants cover each reached fetch, load and store. Protected physical memory covers code, inputs and translation structures and is disjoint from the physical output footprint. The model preserves its covered controls and nonvolatile registers. | The core caller and the Linux/Sail platform. |
| The loaded executable bytes, displacement and link correspond to the pinned runner's fixed ELF coordinates or its common nonwrapping PE or Mach-O slide. | The loader and calling environment. The static checker protects all relevant file-backed ranges. The [load theorem](../../lean/Proofs/QuicPut24Contract.lean) preserves the direct target under the common slide. |

The x86-64 proof uses the scoped decoder with x86lean and the [LLVM instruction mapping](../../tests/verification/nonce-x86_64-llvm23.json).
ARM64 uses the pinned fetched decoder and evaluator. RV64GC uses Sail
fetch, decode and retirement with the scoped integer dispatcher and
compressed expansions. The model replay derives the retired PCs and
effective data addresses. The linked checker compares the modeled fetch
granules with widths computed from the decoded linked instructions.
The ISA implementations and toolchain correspondence remain trusted.

## Confidentiality and timing

The IV, nonce and previous output bytes are private. The packet number,
profile, call and argument addresses, stack and return coordinates, buffer
sizes, zero padding and status are public. The caller keeps the nonce
output private and controls preparation, invocation timing, and subsequent
use of output and clobbers, which may hold secret intermediates.

For equal public coordinates, execution exhibits the same architectural
path and memory access addresses. The timing model assigns
value-independent costs to these reached events and retirement under fixed
public machine history. The platform supplies that timing behavior,
including suitable instruction feature state and value-independent ordinary
RAM effects. The [scoped timing record](../models/quic-nonce.md) identifies
the corresponding ARM DIT, Intel and RISC-V Zkt guidance. Physical timing,
speculation and shared execution require separate evidence.

## Linked development runners

The linked source commit is `99c3dd5aed0950ea16baee24416c7f1e6c0a5e85`.
The runner manifest at `trusted/artifacts-99c3dd5/runners.json` has SHA-256
`73fe0c126ece7e6596517e9b49011efb5ee123d3eeb00b0c8d128bab3a4d67e5`.
The [linked checker](../../tests/verification/check_nonce_baseline_linked.py)
checks the fetched image, both incoming direct calls, their signed
displacements and their first continuation instructions. It requires unique
file-backed executable mappings and rejects overlapping writable mappings
and relocations.

| Target | Entry | `quic_seal` call → continuation | `quic_open` call → continuation |
|---|---|---|---|
| Linux x86-64 | `0x238440` | `0x2386a9 → 0x2386ae` | `0x238a10 → 0x238a15` |
| Windows x86-64 | `0x140013d80` | `0x140013fe9 → 0x140013fee` | `0x140014350 → 0x140014355` |
| macOS x86-64 | `0x100009a90` | `0x100009cf9 → 0x100009cfe` | `0x10000a060 → 0x10000a065` |
| Linux ARM64 | `0x2485f0` | `0x24886c → 0x248870` | `0x248bb8 → 0x248bbc` |
| Windows ARM64 | `0x1400121c0` | `0x14001243c → 0x140012440` | `0x140012788 → 0x14001278c` |
| macOS ARM64 | `0x1000092d0` | `0x10000954c → 0x100009550` | `0x100009898 → 0x10000989c` |
| Linux RV64GC | `0x4e590` | `0x4e7de → 0x4e7e2` | `0x4eb38 → 0x4eb3c` |

| ISA | Fetch image SHA-256 |
|---|---|
| x86-64 | `7793b5ea7dfb2e462a9c814f0b246087aabf4c15e63ccb60683e0e790ade5d02` |
| ARM64 | `5dde7f8b4361e24db004ceacbec1def5e383f2779fabaef560c3c388ba5b3bd2` |
| RV64GC | `2f311697905b039888fa8f737b504adba13fc2d7b507177e4e11649269f01beb` |

## Replay and vectors

The independent candidate-free archive at
`trusted/nonce-baseline-expected-1578463/source.tar` freezes expected commit
`1578463cfc4ec391dbecf489413cbde9cbf324a1` with SHA-256
`6c425bab41c492f8893ef7d0b8a1ad9640df6f060414462595d471d19570aec5`.
Lean 4.29.1 built the expected trees from the archive with the corresponding
shared ISA imports from the Put24 seals and ETHLIB Varint companions from the
Vlen seal. The archive includes the source of the pinned ETHLIB nonce and
its relevant imports.

| Expected archive | SHA-256 |
|---|---|
| `arm64-expected-oleans.tar.gz` | `b706762bb63d583de1df2576ea0f3a05cc63f97eda17f8794063ffb123dd5580` |
| `riscv64-expected-oleans.tar.gz` | `927b6989cd994c35f22ad1781862379363094877bbf480757095bff3cf149237` |
| `x86_64-expected-oleans.tar.gz` | `cf7f81b9eefe539bba870f8b69f9f3eb5fd6aa2db06ffeef2ca38364de6ff843` |

The [replay driver](../../tests/verification/check_nonce_baseline.py) uses
the sealed `replay-9f6e2e9.json` manifest with SHA-256
`9f6e2e9afbc7d8c462dca3be889edcd7d71c9473b816589bc4b6b26431be4424`.
Lean matched the seven theorem providers to their exact expected types.
Each axiom audit found only `propext`, `Quot.sound` and `Classical.choice`.
Fresh `leanchecker` replay passed for all three ISA modules.

The reference audit checked all 16 bytes for the RFC 9001 client Initial
nonce at packet number 2, the full-width value `0xffeeddccbbaa9988`,
and the maximum unsigned 64-bit value.

The integrated Linux runners and native macOS ARM64 runner passed 1,843
vectors and all 12 scenarios, with matching digests and packet counts.
The runner's callable ABI and stack checks passed. The Linux ARM64 and
RV64GC runners used QEMU. The Windows and macOS x86-64 profiles have
static artifact checks in this evidence run.

Section 8 checked marks remain open pending official CI statement, axiom,
kernel and shipped-artifact validation. Runtime loading, establishment of
each entry premise at the two incoming sites, enclosing-path and
concurrency guarantees, and physical timing remain external obligations.
