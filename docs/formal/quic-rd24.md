# `quic_rd24` development verification

The leaf reads three big-endian wire bytes when its accessible extent is at least three. The independent reference delegates the byte interpretation to ETHLIB `ByteOrder.ofBE` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. On shorter input the reference returns status 2, and the proof establishes that the leaf reads only the extent argument and leaves memory unchanged.

| ISA | Theorem | Expected statement | Maximum instructions |
|---|---|---|---|
| x86-64 | `Quic.Rd24.X86_64.quic_rd24.equal` | [`Quic.Rd24.X86_64.Expected`](../../lean/Requirements/QuicRd24X86_64.lean) | 12 |
| ARM64 | `Quic.Rd24.ARM64.quic_rd24.equal` | [`Quic.Rd24.ARM64.Expected`](../../lean/Requirements/QuicRd24ARM64.lean) | 12 |
| RISC-V | `Quic.Rd24.RISCV64.quic_rd24.equal` | [`Quic.Rd24.RISCV64.Expected`](../../lean/Requirements/QuicRd24RISCV64.lean) | 13 |

The expected definitions were sealed at `3635478`. The candidate-free expected modules compiled with Lean 4.29.1 and the pinned ISA and ETHLIB libraries. Their archive SHA-256 is `2b5c01d4011a50c19e3b589117da8254a018542e716c32db5fc1ffef62f36268`. The proofs passed fresh kernel replay and comparison against those expected statements. Each axiom audit found only `propext`, `Classical.choice` and `Quot.sound`. The three proofs establish the fetched instruction path, return status, entire final memory, normal ABI return and exact sequence of data addresses and widths. The trace depends on the public code and argument addresses, extent and, on x86-64, stack address. The ABI return uses the caller's public return target. Callers are responsible for keeping invocation timing and use of the output consistent with their disclosure policy.

## Linked development builds

Seven linked development runners built from `31fa7bfb959016406b6dd6fac441ea9057e8f830` were joined to the independent manifest with SHA-256 `dd194a4fa5d296a4ba23c63c78aa5ef9aa7251874608521d8924c560690b14a1`. Their reader bytes match the independently extracted images:

| ISA | Profiles | Image bytes | SHA-256 |
|---|---|---:|---|
| x86-64 | Linux, macOS, Windows | 39 | `50b42837b2199215d81dcc6ef34fe93fbd92ed07351ccd94f1874304270cce03` |
| ARM64 | Linux, macOS, Windows | 56 | `7817d37e12abdab88344eae257d43e8592f6f35ebc76bfe424669cd6d96a20cc` |
| RISC-V | Linux | 38 | `7de408f6f20e9671c6b2b0418f0fc8022a606591f9620e353e3f9f525c011679` |

The [linked check](../../tests/runner/check_rd24_linked.py) verified both direct certificate-parser calls target the matching reader entry in each runner. It also checked each reader's file-backed executable mapping and excluded overlapping loader fixups. The checker relies on the pinned LLVM disassembler, the linked-format parsers and external manifest and image pins.

The [focused development vectors](../../tests/runner/rd24_linux.c) passed using the x86-64 Linux object natively and the ARM64 and RISC-V Linux objects under QEMU. These vectors include zero-, one- and two-byte extents and the complete three-byte field. They exercise the certificate parser at each possible offset modulo eight, including both truncated fields and an input that reaches the extension checks after both reads succeed.

The standard development runner passed its vector suite for all three Linux runners and the ARM64 macOS runner. The x86-64 macOS and Windows runners were available for static checks. Runtime execution on the development hosts requires Rosetta or a Windows execution environment for those runners.

## Model and caller premises

- The leaf proof starts at the verified core entry with the declared aligned buffers, nonwrapping extents, memory permissions and ABI state. It assumes the running loader preserves the artifact mapping and loaded instruction bytes.
- The x86-64 proof uses the scoped byte decoder and the pinned x86 execution model. The ARM64 proof uses the pinned decoder and executor.
- The RISC-V proof uses the pinned Sail decoder, fetch and retirement with scoped execution of the used instruction forms. Its compressed forms use the standard expansions to Sail base-instruction handlers. The ordinary Linux RAM grants and protected translation footprint are explicit platform premises.
- The two caller adaptors are covered by linked call-target checks and Linux development vectors. The fetched proofs cover the reader leaf. Certificate processing beyond the bounded reads has its own obligations.
- Runtime loader behavior and physical timing require separate evidence. The generated results tables record official CI coverage.

## Registered section 8 baseline

The [function contract](../reference/tls.md#function-quic_rd24) registers proof
ID `equal` at the L0 core boundary from linked entry through return to the
original caller continuation. The [reader requirements](../../lean/Expected/QuicRd24Contract.lean)
apply the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs)
to the fetched ISA models and the [Lean reference](../../lean/Reference/QuicRd24.lean).
The theorem names have the prefix `Quic.Rd24.`.

| Profile | Boundary | Theorem suffix | Expected statement | Success / truncation instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd24X86Baseline.lean) | 12 / 4 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicRd24X86Baseline.lean) | 12 / 4 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicRd24X86Baseline.lean) | 12 / 4 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd24ARM64Baseline.lean) | 12 / 5 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicRd24ARM64Baseline.lean) | 12 / 5 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicRd24ARM64Baseline.lean) | 12 / 5 | 0 |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd24RVBaseline.lean) | 13 / 5 | 0 |

The reader first reads the eight-byte extent. For extents of at least three,
it reads one byte at each of offsets 0, 1 and 2, writes the zero-extended
decoded field as an eight-byte little-endian word and returns status 0. This
write defines all eight output bytes for arbitrary prior contents and leaves
the rest of modeled memory unchanged. At extents 0, 1 and 2 it returns status
2 and preserves the entire modeled memory. Both x86-64 paths also read the
eight-byte return slot. The supplied eight-byte output rules out status 1.
Scratch capacity is zero.

The fetched execution is deterministic and reaches the original continuation
within the listed instruction bound. Its effects are local instruction fetches,
loads, the successful store and return. The leaf has no nested calls,
synchronization, resource transfers, asynchronous operations or external
effects. Forward retirement suffices for progress. The enclosing parser owns
publication and any later commit.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| Argument bases are eight-byte aligned and extents do not wrap. The public count describes independently accessible wire bytes. The count is readable and the output word is writable. A zero extent admits a null wire base. The output is disjoint from wire, count, code and return storage, including aliases and pending accesses. | Both `quic_on_cert` sites check the remaining extent before copying three bytes from the potentially unaligned cursor into aligned storage and pass a separate extent word and output slot. The caller holds the storage through return. The platform supplies ordinary RAM and permissions. |
| Code, inputs and continuation state are stable through return. Concurrent invocations can share immutable inputs and require disjoint outputs. Ownership and lifetimes exclude conflicting accesses, asynchronous release, remapping and DMA. | The caller and platform provide ownership and use ISA-appropriate ordering for publication and reuse. |
| x86-64 uses RDI/RSI/RDX and RAX for status. RSP is 8 modulo 16 and the readable saved continuation and reached addresses are canonical. DF is clear. Return pops eight bytes and preserves the general registers except RAX, RCX and RSP, together with FS/GS bases, SIMD/MMX state, MXCSR and DF. | The core caller and platform provide x86-64-v1 core ABI state and compatible RET. The core convention governs arithmetic flags. Windows-native adaptation is outside this leaf boundary. |
| ARM64 uses X0/X1/X2 and X0 for status. SP is 16-byte aligned, X30 holds the aligned original continuation, and the checked little-endian words and continuation are executable. Return preserves SP and modeled registers except X0/X3/X4/X5. | The core caller and platform provide little-endian Armv8-A and compatible RET under enabled protections. The core convention governs condition state. |
| RV64GC uses A0/A1/A2 and A0 for status. SP is 16-byte aligned, RA holds the halfword-aligned continuation and the entry is word-aligned. Return preserves modeled registers except A0/A3/A4/A5, PC and nextPC. Fetch grants cover the two trailing padding bytes. The writable eight-byte backing is physically distinct from the protected read and translation footprint. | The core caller and Linux platform provide little-endian user execution, [stable RAM and translation](../../lean/Models/RISCV64StableRAM.lean), [word writes](../../lean/Models/RISCV64WordRAM.lean) and the [entry grants](../../lean/Requirements/QuicRd24RISCV64.lean). |
| The live leaf, call and continuation bytes match the checked executable file ranges under a compatible load slide. Executable views and permissions are stable through return. | The loader and platform establish live binding, coherence, compatible fetch and return behavior and the required permissions. |
| The reached instruction and observation semantics agree with hardware. | The model and platform owners establish the pinned ISA semantics, the [x86 instruction mapping](../../tests/verification/rd24-x86_64-llvm23.json) and the RV64 scoped executor and compressed expansion correspondence. |

The target profile, code and data addresses, accessible extent, return state
used by the trace, and allowed machine history are public. With those values
fixed, arbitrary secret field bytes and prior output contents give the same
instruction path and data-access addresses and widths. The extent comparison
with three selects the path. Status discloses truncation and success discloses
the decoded field. The caller owns preparation, invocation timing and
subsequent use, including the cursor advance on success and the TLS decode
alert on truncation.

The timing proposition uses the public fetch and data events and retirement
counts under a fixed environment. The platform supplies value-independent
access and instruction costs for fixed public history, including any required
ARM64 DIT configuration. Physical timing, cache effects and speculation remain
deployment obligations.

## Baseline runners and load binding

The development runner manifest `trusted/artifacts-d996f01/runners.json` has
SHA-256 `b7f70c32384fd9aaf0793bce4dda59e66247e548014aa2893249b67324dc55e1`.
Its build source is `d996f0136439907653a95d1568437bc291274cee` and the runner
dependency is `6df4597fa0c3584d5eef4f89cbc647797316853d`.

| Target | Linked entry VA | Artifact SHA-256 |
|---|---|---|
| Linux x86-64 | `0x23a660` | `89256c115c80b696409c333fbfe10aace439a8ef250a2ea14715a567f2d9e00a` |
| Linux ARM64 | `0x24a7a0` | `af6115bc8f6ddf8c476f00f0b7297a6108cddc99059a7c0fb35a3c67e362ccd0` |
| Linux RV64GC | `0x503f0` | `bb33e2111dd15693cac5bc7ddff267b61cd1ea0db22f4893d9a72366d6588211` |
| macOS x86-64 | `0x10000bcf0` | `dbc8c542b19912d0a3a86f96b3540180f1c4cda2b5e60d1e0de03b9d87574e7e` |
| macOS ARM64 | `0x10000b480` | `986d01a4795b411f6f173d5c4459324ea04775845be733f324f73b037fc86e4f` |
| Windows x86-64 | `0x140015fe0` | `a7ceef441099672ba8d28d31bf7fd685f21f2522abcc8fe1f4e5de9dfb211f2b` |
| Windows ARM64 | `0x140014370` | `9dd86ffc1e74350434ba825ed11d5b641b617ed213bfcf94a42222d5244189e8` |

Both checked direct calls in each runner come from `quic_on_cert`, first for
the certificate list length and then for the certificate length. The recorded
virtual addresses below are in execution order. The replay seal also records
the call encodings, signed displacements and first continuation instruction
bytes.

| Target | Certificate-list call → continuation | Certificate call → continuation |
|---|---|---|
| Linux x86-64 | `0x23caab → 0x23cab0` | `0x23cb20 → 0x23cb25` |
| Linux ARM64 | `0x24ca78 → 0x24ca7c` | `0x24cadc → 0x24cae0` |
| Linux RV64GC | `0x51fca → 0x51fce` | `0x52010 → 0x52014` |
| macOS x86-64 | `0x10000e13b → 0x10000e140` | `0x10000e1b0 → 0x10000e1b5` |
| macOS ARM64 | `0x10000d758 → 0x10000d75c` | `0x10000d7bc → 0x10000d7c0` |
| Windows x86-64 | `0x14001842b → 0x140018430` | `0x1400184a0 → 0x1400184a5` |
| Windows ARM64 | `0x140016648 → 0x14001664c` | `0x1400166ac → 0x1400166b0` |

The [linked checker](../../tests/verification/check_rd24_baseline_linked.py)
matched the sealed reader images and the RISC-V truncation return's aligned
four-byte fetch. The 40-byte RV64 fetch image has SHA-256
`77a7c6fa8dc94b6daba068ec847ce7cf38313429a8ccc5e34c6c061f163a0c39`.
It includes the two bytes `13 00` from the four-byte NOP following the
38-byte reader. All calls target the first leaf byte through their direct
instruction displacement.

The checker requires unique RX file backing and checks writable page
overlaps and fixups for the reader, both calls and the first instruction of
each continuation. ELF uses fixed virtual addresses without a dynamic
loader segment or interpreter. Mach-O uses a common nonwrapping slide
aligned to 4 KiB on x86-64 and 16 KiB on ARM64, with rebases and binds checked.
PE uses preferred image base plus RVA and a common nonwrapping page-aligned
slide, with relocation and import fixups checked. The
[shared load theorem](../../lean/Proofs/QuicPut24Contract.lean)
preserves the direct target under the common slide. The x86 CALL puts the
address five bytes after the call in the return slot. ARM64 BL and RV64 JAL
place the address four bytes after the call in the link register.

## Replay and development vectors

The independently sealed, candidate-free 20-file source archive at
`d8fb3187dbd7dd1db8e951686395dbbd69e6a431` has SHA-256
`0cc1c2acb4fc9752db4599d4fb162d0f923c4dba63d2bc0f722e35072e4192d5`.
It includes the shared baseline, scoped models and requirements, both
reference adapters, and the pinned ETHLIB ByteOrder source. The expected
modules compiled independently with Lean 4.29.1.

| Expected archive | SHA-256 |
|---|---|
| `arm64-expected-oleans.tar.gz` | `adf004bf3ce05ac685f994107cc12e78d39dd47c5e27327cdf02ae66a917b691` |
| `riscv64-expected-oleans.tar.gz` | `d86fd0a2d719b4de8df5484ef9e3973ea85aa455c2e4d8cc441bd5a0c046666d` |
| `x86_64-expected-oleans.tar.gz` | `84e3ca0611ee3b6c89d99aeba3eb629df7e4720e80ed38bfb0aa57f8eba34f27` |
| `byteorder-data.tar.gz` | `25a1baecd5b77a22ac095d263d40884ac82a69128913592c6366cd178cf50035` |

The expected archives and `replay-e4d0909.json` are under
`trusted/rd24-baseline-expected-d8fb318/`. The replay manifest SHA-256 is
`e4d0909e33841eec3f8d702f0346c5499a912ba9b92a4831cc1cbb04dd468bb7`.
Each expected tree combines its archive, the pinned ByteOrder companions from
`trusted/rd8-baseline-expected-59e5066/`, and the corresponding ISA closure
from `put24-arm64-f237434`, `put24-x86-3a1ce9d` or
`put24-riscv64-4d891dd`. The [replay driver](../../tests/verification/check_rd24_baseline.py)
checks the merged tree, tools, artifact manifest, candidate semantic source
identity and checker dependencies. The extractors, format parsers, pinned
LLVM disassembler and correspondence with modeled instruction semantics are
part of the trust inventory.

Fresh Lean 4.29.1 replay passed the declaration-provider and sealed
expected-type checks on all seven profiles. Each audit found exactly
`propext`, `Quot.sound` and `Classical.choice`. The three candidate proof
modules elaborated with `--trust=0` and passed `leanchecker --fresh`. The
development log `quic_rd24_baseline/sealed-replay.log` has SHA-256
`d5b63cbece61c7635160178a2c2ae48ca4be21d0c7ca78a504f2a8dcf73c1b2c`.

The [focused Linux vectors](../../tests/runner/rd24-linux.sh) passed on native
x86-64 and QEMU ARM64 and RV64GC. They cover three representative field values
at extents 0, 1, 2, 3 and 8 with output guards and certificate-parser cases at
every wire offset modulo eight. The full integrated runner passed on those
three Linux ISAs and native ARM64 macOS. The Windows and x86-64 macOS runners
have static linked evidence, with runtime execution unavailable on the
development hosts used for this replay.

## Official validation

The generated `equal` ticks stay empty. Official CI, published build and
complete model provenance, live loader binding and physical timing validation
remain open. Parser proofs for caller staging and enclosing commit behavior
remain separate from the L0 leaf.
