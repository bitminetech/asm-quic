# `quic_rd8` development verification

**Current caller coverage.** Seven calls remain in ServerHello (2), Certificate (1) and ClientHello (4). The CertificateRequest parser reads its own bounded fields and distinguishes malformed signature lists from valid lists with no match. The development records below describe the earlier linked builds.

The leaf reads one byte when its accessible extent is nonzero. The reference applies ETHLIB `ByteOrder.ofBE` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` to the single byte. With zero extent, the reader returns status 2 and reads only the extent word and, on x86-64, the return address. Its memory is unchanged.

| ISA | Theorem | Expected statement | Maximum instructions |
|---|---|---|---|
| x86-64 | `Quic.Rd8.X86_64.quic_rd8.equal` | [Expected](../../lean/Requirements/QuicRd8X86_64.lean) | 6 |
| ARM64 | `Quic.Rd8.ARM64.quic_rd8.equal` | [Expected](../../lean/Requirements/QuicRd8ARM64.lean) | 7 |
| RISC-V | `Quic.Rd8.RISCV64.quic_rd8.equal` | [Expected](../../lean/Requirements/QuicRd8RISCV64.lean) | 7 |

The candidate-free expected source was sealed at `ee258ec` with SHA-256 `5f84c2dc06c41004a6f804b00750fffc81ff876b65c22d43bb7aa304afd17360`. The expected OLean archive compiled from it with Lean 4.29.1 and the pinned ISA and ETHLIB libraries has SHA-256 `5156ef22c6994847ae40fb3f844f7b9c12f0cef66fd108c3a54ec542cd19daa9`. Fresh kernel replay with `--trust=0` and comparison against the sealed expected types passed for each theorem. The axiom closures contain only `propext`, `Classical.choice` and `Quot.sound`. The proofs establish the fetched instruction path, returned status, exact final memory, core ABI return and data-access addresses and widths. The local trace uses the public code and argument addresses, extent, return target and, on x86-64, stack address.

## Linked development builds

The seven runners were built from `d82c2496bc0617ec6c09b833a76f3356d2217ec4`. The independently sealed manifest has SHA-256 `0086e5b25b07fd29f15d85f7bbc9d9ae76aa9b87e396cc3650ec8b2afe5394c1`.

| ISA | Profiles | Image bytes | SHA-256 |
|---|---|---:|---|
| x86-64 | Linux, macOS, Windows | 21 | `0d4f40f18730ef8d3490a6a9c20e78a16372f39d2ac40cc14bc92d5edea0d999` |
| ARM64 | Linux, macOS, Windows | 36 | `3faf56453992ca82dcd96c90c9ca998f075080d9cb4de350bf7aa1f58b1125a2` |
| RISC-V | Linux | 22 | `4e1338ac54ef48991f1b45492c20847842fb47d670cadf1c76c7a318814d5603` |

The [linked checker](../../tests/runner/check_rd24_linked.py), run with `--reader quic_rd8`, matched each reader to the independent image, checked its executable file mapping and excluded overlapping loader fixups. It verified all nine direct call sites across the ServerHello, ALPN, CertificateRequest, Certificate and ClientHello parsers in each runner. The expected model images also matched the independently sealed linked bytes. The check depends on the pinned LLVM disassembler, linked-format parsers and external manifest and image digests.

The [focused Linux vector runner](../../tests/runner/rd8-linux.sh) passed natively on x86-64 and under QEMU on ARM64 and RISC-V. It checks every byte value, a null wire address at zero extent, unchanged short-path output, the two output guard words and all nine parser call sites at each wire alignment modulo eight. The standard development runner passed on the three Linux ISAs and on ARM64 macOS. The x86-64 macOS and Windows runners passed the static checks. The development hosts lacked a runtime for those three runners.

## Model and caller premises

- The leaf proof starts at the core entry with the documented aligned buffers, nonwrapping extents, permissions and ABI state. It assumes the runtime loader preserves the artifact mapping and instruction bytes.
- The x86-64 proof uses a scoped byte decoder and the pinned x86 execution model. The ARM64 proof uses the pinned decoder and executor.
- The RISC-V proof uses pinned Sail fetch, decode and retirement with scoped execution of the instruction forms used here. The compressed instructions expand into Sail base handlers. The ordinary Linux RAM grants and protected translation footprint are explicit platform premises.
- Parser frame setup and bounds checks precede each modeled call. The caller owns the wire range and extent, the aligned staging, invocation timing and use of the returned byte. Parser behavior beyond the reader, runtime loader behavior and physical timing have separate obligations.
- Official CI coverage is tracked by the generated results tables.

## Registered section 8 baseline

The [function contract](../reference/tls.md#function-quic_rd8) registers proof
ID `equal` for the L0 core from the linked entry through return to its
original caller continuation. The target statements instantiate the
[section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs)
with the [reader requirements](../../lean/Expected/QuicRd8Contract.lean),
the scoped ISA fetch models and the [Lean reference](../../lean/Reference/QuicRd8.lean).
The theorem names below have the prefix `Quic.Rd8.`.

| Profile | Boundary | Theorem suffix | Expected statement | Success / truncation instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd8X86Baseline.lean) | 6 / 4 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicRd8X86Baseline.lean) | 6 / 4 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicRd8X86Baseline.lean) | 6 / 4 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd8ARM64Baseline.lean) | 7 / 5 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicRd8ARM64Baseline.lean) | 7 / 5 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicRd8ARM64Baseline.lean) | 7 / 5 | 0 |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicRd8RVBaseline.lean) | 7 / 5 | 0 |

With independently accessible extent zero, execution returns status 2,
leaves all model memory unchanged and reads only the extent and, on x86-64,
the saved return address. Every byte value is accepted at nonzero extent.
The successful execution reads the first byte, writes its zero-extended
little-endian word to the eight-byte output and returns zero. Each successful
write fully defines the output regardless of its prior contents. There is
zero scratch capacity and sufficient output capacity excludes status 1.
The exact memory relation accounts for all bytes outside the output.

Fetched replay terminates at the original continuation within the
instruction bound. Both paths consist of ordinary instruction fetches,
local data accesses, branch and return. There are no nested callees,
allocations, resource releases, ownership transfers, synchronization
operations, callbacks, OS actions, queues or pending effects. Commit and
publication by enclosing parsers are caller obligations. Forward retirement
is sufficient for progress at this boundary.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| The input has the supplied accessible extent, the count word is readable, and the output word is writable. All three bases meet the documented eight-byte alignment and the regions are nonwrapping. A zero extent may have a null wire address. The exclusive output lease is separated from the wire, count, code, return storage and outstanding accesses, including physical aliases. | Each core caller owns its cursor/end check, aligned staging, accessible extent and lease through return. The platform supplies ordinary RAM with the specified permissions. The parser entry setup is trusted here. |
| Code, readable inputs and return state stay stable through return. Concurrent invocations may share immutable inputs and must have disjoint outputs. No asynchronous unwind, conflicting release, callback, write, remapping or DMA occurs during the call. | The caller and process/platform owner preserve lifetimes and use ISA-appropriate publication and reuse ordering. |
| x86-64 uses RDI/RSI/RDX and RAX for status. RSP is 8 modulo 16 at entry, the saved continuation is canonical and readable, DF is clear, and reached addresses are canonical. The return pops the saved eight-byte slot, preserves the other general registers and the modeled segment bases, SIMD/MMX state, MXCSR and DF, with arithmetic flags governed by the core convention. | The core caller and platform establish the x86-64-v1 core convention and compatible RET behavior. Windows-native argument adaptation belongs to the outer shell. |
| ARM64 uses X0/X1/X2 and X0 for status. SP is 16-byte aligned and X30 holds the aligned original continuation. The loaded RX code consists of the nine checked little-endian words. The return preserves SP and modeled registers other than X0/X3, with NZCV governed by the core convention. | Core caller and platform establish little-endian Armv8-A and compatible RET behavior, including enabled platform protections. |
| RV64GC uses A0/A1/A2 and A0 for status. SP is 16-byte aligned, RA contains the original halfword-aligned continuation, and the entry is word-aligned. RV64 preserves modeled registers except A0/A3/A4, PC and nextPC. The fetch grants cover the two terminal padding bytes, and the output has a physically distinct eight-byte backing range. | Core caller and Linux platform establish ordinary little-endian user execution, the [stable translation and RAM premises](../../lean/Models/RISCV64StableRAM.lean), [word writes](../../lean/Models/RISCV64WordRAM.lean) and [entry grants](../../lean/Requirements/QuicRd8RISCV64.lean). |
| Runtime call and leaf bytes equal the protected file-backed executable ranges. The runtime uses a common nonwrapping slide as specified below, valid executable continuations and stable instruction views with model-compatible fetch and return. | Loader and process/platform owner establish live mapping, coherence, permissions and binding. |
| Reached instruction and observation semantics correspond to hardware. | Model and platform owners establish the pinned ISA semantics, the [reviewed x86 LLVM-to-model mapping](../../tests/verification/rd8-x86_64-llvm23.json), and the scoped RV64 execution forms and standard compressed expansion correspondence. |

The profile, code and argument addresses, accessible extent, stack address,
return target and allowed machine history are public. Only the Boolean
extent test affects the branch. At fixed public inputs the fetched steps and
data-access addresses and widths are equal for any wire byte and prior output
contents. The status discloses truncation, and the designated eight-byte
output discloses the decoded byte on success. The caller owns confidentiality
of preparation, invocation timing and subsequent use of results.

The timing proposition uses public fetch and data-access events with a fixed
environment and retirement cost. Value-independent cost for the reached
instruction classes, ordinary RAM, and return under fixed public history is a
platform premise. The platform owns features such as ARM64 DIT when needed.
Physical timing, speculative and microarchitectural effects, and activity
outside the core boundary remain open to separate evidence.

## Baseline runners and load binding

The runner manifest `trusted/artifacts-158ad9f/runners.json` has SHA-256
`b3840dc9af260a6e94a28f640904741f9434a198e1304e1805653dc949b41c3a`.
Its build source is `158ad9f13fbc24a6a380f4130a2a889a29ba3cb8`, with identical
build inputs at baseline base `89b1bf09af0ce8e743f1ec9a11c2c9dafd6c142b`.
The runner dependency is `6df4597fa0c3584d5eef4f89cbc647797316853d`.

| Target | Linked entry VA | Artifact SHA-256 |
|---|---|---|
| Linux x86-64 | `0x23a5c0` | `57beaeeb0c6d4fa4f2126381c681c6fd61c028bba3b0a3b586ca866d49337162` |
| Linux ARM64 | `0x24a6b0` | `264117d6bfab68f8b0442389bcbba74c758469fa9a6299df1795e106ade3a350` |
| Linux RISC-V | `0x50300` | `52c2528c9f4b676092062c1a22259e355b1e0bb22e2be98d08f3c8f2ccbe5d7f` |
| macOS x86-64 | `0x10000bc50` | `6a631c4fa53ecc4806aa69b69edddf6be031246c16f16530f738d78f3e80ff3c` |
| macOS ARM64 | `0x10000b390` | `56a387cbda82af73d76d9d5c2cdbbc659262efee08a1f17064f48b512b8095cb` |
| Windows x86-64 | `0x140015f40` | `9fa5bb765f7b78ae24c000271193f9bf3e3ac25dd57ead29db9ccc49ee50c109` |
| Windows ARM64 | `0x140014280` | `b9a7ca3fc9912c6ef54776089cdefae13af1fc439dcd9b2b339720ef02d1e7f1` |

The [linked checker](../../tests/verification/check_rd8_linked.py) matched
every reachable instruction and RISC-V's two fetched padding bytes `13 00`
in the following NOP. The padded RISC-V image hash is
`9fd1613dc205a73fc52349031105aecb6c3d641408299e75800e9dbb313b74fd`.
Its first 22 bytes and both other ISA images match the earlier independent
reader image pins. Each runner has nine direct calls, two in
`quic_on_server_hello`, one each in `quic_alpn_libp2p`, `quic_on_cr` and
`quic_on_cert`, and four in `quic_on_client_hello`. The immutable replay
manifest records each exact caller, linked call VA, encoding, signed target
displacement and continuation. Every direct call lands at the first checked
leaf byte. No recorded path goes through a veneer, stub, relay or dynamic
symbol binding.

The checker verifies unique RX file backing, writable segment page exclusion
and relocation exclusion for the leaf, each call and the decoded first
instruction at every continuation. ELF uses checked fixed virtual addresses
with no interpreter or dynamic loader segment. Mach-O uses a nonwrapping
common dyld slide aligned to 4 KiB on x86-64 and 16 KiB on ARM64, with rebase
and bind records checked for overlap. PE uses preferred image base plus RVA
with a common nonwrapping page-aligned slide, with base relocations and import
fixups checked for overlap. The shared Lean load theorem preserves each
relative target under that common slide. The saved continuation or link
register points to the address just after the five-byte x86 CALL or
four-byte ARM BL or RV JAL. The runtime premises above establish the load
mapping and permissions that the static checks require.

## Replay and outstanding validation

The expected-only source seal is commit
`59e50666775e23bd15c718c3865144bde557768c`, SHA-256
`631150be7dd86b893924ebd267f35f977f1048d9b551b221dd4b577308c00492`.
The four Expected modules and complete local semantic source closure,
including the pinned ETHLIB ByteOrder source, were compiled separately from
candidate proof modules with Lean 4.29.1.

| Expected archive | SHA-256 |
|---|---|
| `arm64-expected-oleans.tar.gz` | `e5595dad2efc58c07630ef2eb31709e1288104b98b55ebffd8ff7378f24f0810` |
| `riscv64-expected-oleans.tar.gz` | `00a39faaeee139244744b84f5f2a206e822528cffb207c1a2333d9ede30ad86d` |
| `x86_64-expected-oleans.tar.gz` | `c963cc047eebb71779a3b99dcc16efe1cef34f025436e98e0679da6f0ebda395` |
| `byteorder-data.tar.gz` | `25a1baecd5b77a22ac095d263d40884ac82a69128913592c6366cd178cf50035` |

The immutable archives and replay manifest are under
`trusted/rd8-baseline-expected-59e5066/`. The manifest
`replay-9c1843c.json` has SHA-256
`9c1843c28a52e562f634fbc826683852f1bfb8c85496697e89c1c607c3c04f36`.
For each ISA, the expected tree combines its archive and the ByteOrder
companions with the corresponding pinned ISA OLean closure from
`put24-arm64-f237434`, `put24-x86-3a1ce9d` or `put24-riscv64-4d891dd`.
The [replay driver](../../tests/verification/check_rd8_baseline.py) pins the
runners, tools, checker dependencies and expected trees. It extracts the
model image, checks code placement, and uses fresh Lean elaboration, provider
and type comparison, axiom collection, and kernel replay. Extraction,
format and disassembly tools and the checked semantic correspondence are
part of the trust inventory.

Fresh replay using the immutable manifest passed for all seven profiles.
Lean verified the registered type and declaration providers and audited
exactly `propext`, `Quot.sound` and `Classical.choice` for each theorem.
The three ISA proof modules passed `leanchecker --fresh`. The development
log is `quic_rd8_baseline/sealed-replay.log`, SHA-256
`a141723a656674d59aa21b8f4c507fef398c2004dca889bf0b94e7fff75492e1`.
The focused Rd8 vectors and full baseline Linux runner also passed on
native x86-64 and under QEMU on ARM64 and RISC-V.

The development runners predate this registration. Official CI, published
build provenance, platform runtime binding evidence and physical timing
validation remain outstanding. The generated verification ticks stay empty
pending official validation.
