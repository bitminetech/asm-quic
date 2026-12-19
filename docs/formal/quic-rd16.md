# `quic_rd16` development verification

**Current caller coverage.** Twenty-seven calls remain in ServerHello (9), EncryptedExtensions (3), Certificate (1), CertificateVerify (2) and ClientHello (12). The CertificateRequest parser reads its own bounded fields and distinguishes malformed signature lists from valid lists with no match. The development records below describe the earlier linked builds.

The leaf reads a two-byte big-endian field when the independently supplied extent is at least two. Its reference applies ETHLIB `ByteOrder.ofBE` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. A short input returns status 2 and leaves memory unchanged. The short path reads the extent word and, on x86-64, the return address.

| ISA | Theorem | Expected statement | Maximum instructions |
|---|---|---|---:|
| x86-64 | `Quic.Rd16.X86_64.quic_rd16.equal` | [Expected](../../lean/Requirements/QuicRd16X86_64.lean) | 9 |
| ARM64 | `Quic.Rd16.ARM64.quic_rd16.equal` | [Expected](../../lean/Requirements/QuicRd16ARM64.lean) | 9 |
| RISC-V | `Quic.Rd16.RISCV64.quic_rd16.equal` | [Expected](../../lean/Requirements/QuicRd16RISCV64.lean) | 10 |

The candidate-free source closure was sealed at `135576a` with SHA-256 `085f7cddb989a8dd1893531f7460e29ed0f2441e78d19bf6ce70ec54a99cf0e7`. The corresponding OLean archive has SHA-256 `e87fd7aaeafe2c4e0d9e038000e8f3416cd87cc1bddc03772494fc4f0de0f46f`. Fresh Lean 4.29.1 kernel replay with `--trust=0` passed the sealed expected-type comparison for all three theorems. Each axiom closure contains only `propext`, `Classical.choice` and `Quot.sound`.

The proofs establish the fetched instruction path, status, exact final memory, core ABI return, and data-access addresses and widths. The trace is determined by public code and argument addresses, the extent, and the return target and stack address where applicable. The two input bytes may be secret. The decoded 64-bit output is the permitted disclosure. The leaf uses a public extent comparison and fixed-width loads, shifts, OR and a store. Its architectural trace proof covers the modeled instructions and memory accesses. Physical instruction latency, cache behavior, speculation and scheduling remain platform obligations.

## Linked development builds

The seven runners were built at `025b37f73376e5a50ca0a5e454b13ffe33d8eb75`. The independently sealed manifest has SHA-256 `3b602b929383c32aff4ca7656e2525bc40e6069c7722c637752f6e57b8d2908b`.

| ISA | Profiles | Image bytes | SHA-256 |
|---|---|---:|---|
| x86-64 | Linux, macOS, Windows | 30 | `2a5ea0c8c0f2bc8c4f7b201799f13e1fa39f47384ed8a4905a533fea078a59cc` |
| ARM64 | Linux, macOS, Windows | 44 | `d2d400ecce206962445eb103b5aaeedfda57dc26abb80a47be7f1afab092e27d` |
| RISC-V | Linux | 30 | `bd8323ea0e72617af78966a760fb35ed5a0f725153fed72933fc7ecf280bb7ae` |

The [linked checker](../../tests/runner/check_rd24_linked.py) with `--reader quic_rd16` matched each reader to its independently sealed model image, checked the executable file mapping and excluded overlapping loader fixups. It compared every direct call's encoded target with the linked entry in each runner. The 33 sites are distributed across ServerHello (9), EncryptedExtensions (3), ALPN (1), signature algorithms (2), CertificateRequest (3), Certificate (1), CertificateVerify (2) and ClientHello (12).

The [focused Linux vector runner](../../tests/runner/rd16-linux.sh) passed natively on x86-64 and under QEMU on ARM64 and RISC-V. It tests all 65,536 field values at extents 0, 1, 2 and 8, with a null wire address at zero extent and guard words on both sides of the output. It also exercises the ALPN and signature-algorithm readers at all eight wire alignments with truncated and complete vectors. The existing focused `quic_rd8` and `quic_rd24` runners also passed against the changed TLS object on all three Linux ISAs. The full development runner passed on Linux for all three ISAs and on ARM64 macOS. macOS x86-64 and Windows on both ISAs have static evidence.

## Model and caller premises

- The proof starts at the leaf entry with aligned buffers, valid nonwrapping extents, permissions, disjoint output and core ABI state. Runtime loading must preserve the checked mapping and instruction bytes. The linked check uses the pinned LLVM disassembler, the file-format parsers and the sealed manifest and image digests.
- The x86-64 model uses the scoped decoder for the linked encodings and pinned instruction semantics. ARM64 uses the pinned decoder and executor. RISC-V uses pinned Sail fetch, decode and retirement with scoped execution of the used forms and compressed instructions expanded into the corresponding Sail base handlers. Ordinary Linux RAM grants and the protected translation footprint are entry premises.
- TLS callers bound the two byte copies by the remaining wire extent, then place the field, count and output in disjoint aligned stack slots. The x86-64 staging restores both incoming argument registers. ARM64 and RISC-V use the scratch argument registers clobbered by the old reader, preserving the live extension type carried by the caller. Each site keeps its existing alert or predicate result for short input, including the ServerHello version alert on its supported-version read.
- The leaf trace starts after frame setup and staging. Callers own public parsing shape, invocation timing and use of decoded lengths, IDs and algorithms, including parser branches and TLS alert disclosure. Proofs of the full TLS parsers, their integration and runtime target selection, and physical target timing remain separate obligations.
- Official CI coverage is tracked by the generated results tables.

## Registered section 8 baseline

The [function contract](../reference/tls.md#function-quic_rd16) registers proof
ID `equal` at the L0 core boundary from the linked entry through return to the
original caller continuation. The [reader requirements](../../lean/Expected/QuicRd16Contract.lean)
instantiate the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs)
over the scoped fetched ISA models and the [Lean reference](../../lean/Reference/QuicRd16.lean).
The theorem names have the prefix `Quic.Rd16.`.

| Profile | Boundary | Theorem suffix | Expected statement | Success / truncation instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd16X86Baseline.lean) | 9 / 4 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicRd16X86Baseline.lean) | 9 / 4 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicRd16X86Baseline.lean) | 9 / 4 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd16ARM64Baseline.lean) | 9 / 5 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicRd16ARM64Baseline.lean) | 9 / 5 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicRd16ARM64Baseline.lean) | 9 / 5 | 0 |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd16RVBaseline.lean) | 10 / 5 | 0 |

Every two-byte value is accepted with an independently accessible extent of at
least two. The routine reads the eight-byte count and the first two wire bytes,
writes the decoded value as an eight-byte little-endian word and returns status
0. The write fully defines the output for any prior contents. At extents zero
and one the routine reads the count, returns status 2 and leaves all modeled
memory unchanged. Both x86-64 paths also read the saved eight-byte return
address. The eight-byte writable output suffices to rule out status 1. Scratch
capacity is zero.

Each fetched path reaches the original continuation within its instruction
bound. Ordinary instruction fetches, local loads, the single successful store
and return account for the effects at the leaf boundary. The leaf has no nested
callees, callbacks, OS interactions, synchronization, resource transfers or
pending accesses. The enclosing parser owns any later commit and publication.
Forward retirement suffices for progress.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| Argument bases are eight-byte aligned and the extents are nonwrapping. The independently supplied count describes the accessible wire region. The count word is readable and the output word is writable. A zero extent admits a null wire base. The output lease is disjoint from wire, count, code, return storage and pending accesses, including physical aliases. | Each core caller establishes the cursor/end check, aligned staging, count and output lease through return. The platform supplies ordinary RAM and permissions. |
| Code, readable inputs and return state stay stable through return. Concurrent calls can share immutable inputs and require disjoint outputs. Lifetimes exclude conflicting accesses, asynchronous release, remapping and DMA during the call. | The caller and process/platform owner establish ownership and use ISA-appropriate ordering for publication and reuse. |
| x86-64 uses RDI/RSI/RDX and RAX for status. RSP is 8 modulo 16, the saved continuation is readable, reached addresses are canonical and DF is clear. Return pops the eight-byte slot and preserves general registers other than the modeled RAX, RCX and RSP changes. FS/GS bases, SIMD/MMX state, MXCSR and DF are preserved. | The core caller and platform establish the x86-64-v1 core ABI and compatible RET behavior. Arithmetic flags are governed by the core convention. Windows-native adaptation belongs to an outer boundary. |
| ARM64 uses X0/X1/X2 and X0 for status. SP is 16-byte aligned, X30 holds the aligned original continuation and the checked little-endian words are executable. The proof preserves SP and modeled registers other than X0/X3/X4, with condition state governed by the core convention. | The core caller and platform establish little-endian Armv8-A and compatible RET under enabled protections. |
| RV64GC uses A0/A1/A2 and A0 for status. SP is 16-byte aligned, RA holds the halfword-aligned continuation and entry is word-aligned. The proof preserves modeled registers other than A0/A3/A4, PC and nextPC. Fetch grants cover the two terminal padding bytes. The eight-byte output backing is physically distinct from the protected read and translation footprint. | The core caller and Linux platform establish ordinary little-endian user execution, [stable RAM and translation](../../lean/Models/RISCV64StableRAM.lean), [word writes](../../lean/Models/RISCV64WordRAM.lean) and [entry grants](../../lean/Requirements/QuicRd16RISCV64.lean). |
| The runtime leaf, call and continuation bytes match the protected file-backed executable ranges. The load slide is compatible with the checked file mapping. Executable views are stable through return. | The loader and process/platform owner establish live binding, permissions, coherence and compatible fetch and return. |
| The reached instruction and observation semantics match hardware. | The model and platform owners establish the pinned ISA semantics, the [reviewed x86 instruction mapping](../../tests/verification/rd16-x86_64-llvm23.json), and RV64 scoped execution and compressed expansion correspondence. |

The profile, addresses, accessible extent and allowed machine history are
public. At fixed public inputs the fetched steps and data addresses and widths
are equal for arbitrary secret wire bytes and prior output contents. Only the
comparison with two affects the branch. Status discloses truncation and the
successful eight-byte output discloses the decoded field. The caller owns
confidentiality of preparation, invocation timing and subsequent use.

The timing proposition uses public fetch and data-access events and a fixed
environment and retirement cost. Value-independent access and instruction
costs under fixed public history are platform premises. The platform owns
features such as ARM64 DIT where needed. Physical timing, speculation and
microarchitectural effects remain deployment obligations.

## Baseline runners and load binding

The runner manifest `trusted/artifacts-d996f01/runners.json` has SHA-256
`b7f70c32384fd9aaf0793bce4dda59e66247e548014aa2893249b67324dc55e1`.
Its build source is `d996f0136439907653a95d1568437bc291274cee` and the runner
dependency is `6df4597fa0c3584d5eef4f89cbc647797316853d`.

| Target | Linked entry VA | Artifact SHA-256 |
|---|---|---|
| Linux x86-64 | `0x23a640` | `89256c115c80b696409c333fbfe10aace439a8ef250a2ea14715a567f2d9e00a` |
| Linux ARM64 | `0x24a770` | `af6115bc8f6ddf8c476f00f0b7297a6108cddc99059a7c0fb35a3c67e362ccd0` |
| Linux RV64GC | `0x503d0` | `bb33e2111dd15693cac5bc7ddff267b61cd1ea0db22f4893d9a72366d6588211` |
| macOS x86-64 | `0x10000bcd0` | `dbc8c542b19912d0a3a86f96b3540180f1c4cda2b5e60d1e0de03b9d87574e7e` |
| macOS ARM64 | `0x10000b450` | `986d01a4795b411f6f173d5c4459324ea04775845be733f324f73b037fc86e4f` |
| Windows x86-64 | `0x140015fc0` | `a7ceef441099672ba8d28d31bf7fd685f21f2522abcc8fe1f4e5de9dfb211f2b` |
| Windows ARM64 | `0x140014340` | `9dd86ffc1e74350434ba825ed11d5b641b617ed213bfcf94a42222d5244189e8` |

The [linked checker](../../tests/verification/check_rd16_linked.py) matched
the earlier independently sealed reader bytes and the two `01 00` bytes
of the following RV64 C.NOP. The 32-byte RV64 fetch image has SHA-256
`16fe6e7f0fd2e0cbd6f9fe2ae118a7e32e93df6231fad2375d81de63dc2edac1`.
Each runner has 33 direct calls across the eight parser routines listed above.
The immutable replay manifest records the exact caller, call address, encoding,
signed displacement, continuation and its first instruction bytes. Every call
targets the first leaf byte directly. The edges require no veneer, relay, stub
or dynamic symbol lookup.

The checker verifies unique RX file backing, exclusion of writable segment
pages and exclusion of relocations for the leaf, every call and the first
continuation instruction. ELF uses fixed virtual addresses without a dynamic
loader segment or interpreter. Mach-O uses a nonwrapping common dyld slide
aligned to 4 KiB on x86-64 and 16 KiB on ARM64, with rebase and bind overlaps
checked. PE uses preferred image base plus RVA with a common nonwrapping
page-aligned slide, with base-relocation and import-fixup overlaps checked.
The [shared load theorem](../../lean/Proofs/QuicPut24Contract.lean) preserves
the relative target under the common slide. The saved continuation or link
register points just after the five-byte x86 CALL or the four-byte ARM64 BL or
RV64 JAL. The loader premises establish the live mapping and permissions.

## Replay and outstanding validation

The independent expected-only source archive has SHA-256
`25a25166829ea520d552d369b9e99d2a7267f4448bc58d0ab7e7bd4fbdaa1a3d`
and comes from expected source commit
`9693476d8008379e7d0caa9112c1af21b1f06864`. Its 19-file local closure
includes the shared baseline, the model and reader requirements, and the
pinned ETHLIB ByteOrder source. The expected modules were compiled separately
with Lean 4.29.1.

| Expected archive | SHA-256 |
|---|---|
| `arm64-expected-oleans.tar.gz` | `e0e0f5961ab38e49b3a42492e203d7f13fc0664e8375e0021f5aeab0df31d697` |
| `riscv64-expected-oleans.tar.gz` | `bd7cd0168f7e158ad936a3668a6f3247d186baa97d0c6c08012322aae21a23d3` |
| `x86_64-expected-oleans.tar.gz` | `0e33642d1edd8a5239f20b11c85f135b5c4adeff8356b97af13e5f8870ac84c5` |
| `byteorder-data.tar.gz` | `25a1baecd5b77a22ac095d263d40884ac82a69128913592c6366cd178cf50035` |

The expected archives and immutable manifest `replay-29d7aea.json` are
under `trusted/rd16-baseline-expected-9693476/`. The manifest SHA-256 is
`29d7aeaa25bf4073d880ad8fd435a7ff08631d2cfa30357fc95fd372cdfe786e`.
Each expected tree combines its archive, the ByteOrder companions from
`trusted/rd8-baseline-expected-59e5066/` and the corresponding pinned ISA
closure from `put24-arm64-f237434`, `put24-x86-3a1ce9d` or
`put24-riscv64-4d891dd`. The [replay driver](../../tests/verification/check_rd16_baseline.py)
pins these trees, the runner manifest, the tools and checker dependencies.
The extractors, file format and disassembly tools and the checked
correspondence with modeled instructions are part of the trust inventory.

Fresh replay passed declaration-provider and expected-type checks for all
seven profiles. The axiom audits accepted exactly `propext`, `Quot.sound`
and `Classical.choice`. All three proof modules passed
`leanchecker --fresh` after fresh elaboration with `--trust=0`. The
development log `quic_rd16_baseline/sealed-replay.log` has SHA-256
`c8c3776702461a36691685412f48fdd74e24cb43a6173c7c1eaeac75b1eef094`.

The focused vectors passed natively on Linux x86-64 and under QEMU on Linux
ARM64 and RV64GC, including all 65,536 field values at extents 0, 1, 2 and 8.
The full integrated runner passed on the same Linux profiles and on native
macOS ARM64. The available runtime hosts lack Windows and macOS x86-64
execution, so those three builds have linked evidence.

Official CI, published build and complete model provenance, runtime loader
binding evidence and physical timing validation remain open. The generated
verification ticks stay empty pending official validation.
