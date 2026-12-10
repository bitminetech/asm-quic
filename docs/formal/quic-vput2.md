# quic_vput2 baseline registration

The L0 core boundary begins at the linked leaf entry and ends at the original
caller continuation. The [function contract](../reference/node.md#function-quic_vput2)
uses the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs).
Its [Lean reference](../../lean/Reference/QuicVput2.lean) uses EthLib QUIC
`Varint.encodeWithList` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`, with width
selector 1 even for values below 64.

| OS and ISA | Boundary | Theorem suffix | Expected type | Instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicVput2X86Baseline.lean) | 8 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicVput2X86Baseline.lean) | 8 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicVput2X86Baseline.lean) | 8 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicVput2ARM64Baseline.lean) | 7 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicVput2ARM64Baseline.lean) | 7 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicVput2ARM64Baseline.lean) | 7 | 0 |
| Linux RV64GC | ELF core | `RISCV64Entry.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicVput2RVBaseline.lean) | 7 | 0 |

The proof ID is `equal` and the common namespace prefix is `Quic.Vput2`.
The target types apply [`Quic.Baseline.Equal`](../../lean/Proofs/Baseline.lean)
to the [profile requirements](../../lean/Expected/QuicVput2Contract.lean).
The reference input is an eight-byte little-endian word in `0..16383`.
Each admitted execution reads that word, writes exactly two bytes and returns
zero. It preserves the six remaining output bytes and admits every initial
output value. The caller supplies eight bytes of output capacity without a
size header. There are zero scratch bytes. The fixed-capacity contract rules
out `BUFFER_TOO_SMALL` and failure after any store.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| Eight initialized readable input bytes and eight writable non-executable output bytes have independent extents and eight-byte-aligned bases. The input represents a value below 16384. The exclusive output lease is disjoint from input, code, return storage and pending access footprints, including physical aliases. | Trusted core caller establishes the value bound, extents and leases. The shell and platform supply ordinary RAM, permissions and lifetime through return. |
| Instruction and data views remain coherent. The invocation retires without asynchronous unwind, cancellation, reclamation, MMIO, conflicting DMA or concurrent writes. Concurrent invocations may share immutable input and have disjoint outputs. | Caller and platform establish physical separation and exclude conflicting accesses. The caller synchronizes publication and reuse, including acquire/release ordering on weakly ordered systems. |
| x86-64 core uses RDI/RSI, DF clear, RSP equal to 8 modulo 16 and an eight-byte readable saved continuation. Instruction, input, output, stack and continuation addresses are canonical. RET pops eight bytes. | Caller and platform establish the x86-64-v1 core convention. The Windows shell owns adaptation from the native Microsoft ABI before entering the internal core convention. The platform supplies model-compatible RET, including any active return protection. |
| ARM64 core uses X0/X1, SP aligned to 16 bytes and X30 holding the original aligned continuation. The code mapping contains the full seven-word image. | Caller and platform establish the link, little-endian Armv8-A execution and model-compatible RET with any active return protection. |
| Linux RV64GC core uses A0/A1, SP aligned to 16 bytes, RA holding the original halfword-aligned continuation and a word-aligned entry. The fetch grants cover the terminal padding bytes. | Caller and platform establish little-endian user execution, the [stable ordinary RAM boundary](../../lean/Models/RISCV64StableRAM.lean) and [entry grants](../../lean/Requirements/QuicVput2RISCV64Entry.lean), including stable translation, protected input, fetch and page-table footprints, and physically distinct output locations. |
| Runtime call and leaf bytes equal the checked file-backed executable ranges. Model-compatible permissions, valid executable continuations and the instruction view and binding stay stable through return. | The loader and process/platform owner supply the live identity, permissions, slide and coherence. |
| Reached instruction semantics and the observation projection correspond to the hardware. | Platform and model owners establish the [ARM64](../models/arm64.md), [x86/Sail](../models/isa.md) and [vput2](../models/quic-vput2.md) model relations. The x86 model relies on the [reviewed LLVM 23 mapping](../../tests/verification/vput2-x86_64-llvm23.json). The RV64 restricted dispatcher relies on the reviewed correspondence with the pinned full Sail dispatcher for the seven reached forms. |

The leaf has a fixed load, arithmetic, two byte stores and a return. Its
instruction coverage and exact effects leave no callee, allocation, retained
resource, callback, queue, pending OS access, synchronization primitive or
ownership transfer. The calling boundary retains the output lease and owns
any enclosing commit and its accounting. Forward retirement is a platform
premise. The leaf has no retry, polling, blocking or OS completion dependency.

The x86-64 leaf additionally reads the saved return word. It preserves the
modeled general registers aside from RAX, RCX and the return pop on RSP,
and preserves segment bases, SIMD/MMX state, MXCSR and DF. Arithmetic flags
and undefined-bit oracle use follow the core convention. ARM64's exact
effect changes the two bytes, X0, X2, X3 and the PC. RV64's register frame
allows A0, A2, A3, PC and nextPC to change. Its physical memory frame permits
writes only to the two physical output bytes. The modeled choice, tags,
cycle-count and Sail-output fields are preserved.

## Confidentiality and timing

Public data are the profile, fixed capacities, entry and continuation, input
and output addresses, SP and allowed public machine history. The input may
be secret. The two encoded bytes are the permitted disclosure, and the
status is always zero. The access projection fixes architectural control,
addresses, widths and instruction count at equal public keys. The external
caller owns preparation, invocation timing and use of results. It also
keeps temporaries inside the trusted boundary, including input retained in
RCX, X2 or A2 and any register snapshots containing such values. The six
unchanged output bytes remain the caller's responsibility.

The clock model charges for public fetch and data-access events, including
the x86-64 return-address load, plus public retirement cost. It proves equal
modeled duration for equal public keys and fixed environment history. The
deployer and hardware owner must establish the value-independent costs on
ordinary RAM and each reached form for the selected implementation.

| Profiles | Timing coverage |
|---|---|
| Linux, Windows and macOS x86-64 | MOV, fixed-count SHR, OR, XOR and RET, including return protection and the return load |
| Linux, Windows and macOS ARM64 | LDR, UBFM, ORR, STRB, MOVZ and RET. A DIT-based attestation must establish coverage and keep DIT enabled through return. |
| Linux RV64GC | C.LD, SRLI, ORI, SB, C.LI and C.JR |

## Linked artifacts

The pinned development runner manifest is
`trusted/artifacts-158ad9f/runners.json`, SHA-256
`b3840dc9af260a6e94a28f640904741f9434a198e1304e1805653dc949b41c3a`.
It records asm-quic `158ad9f13fbc24a6a380f4130a2a889a29ba3cb8`,
asm-crypto `6df4597fa0c3584d5eef4f89cbc647797316853d`, build inputs, tool
digests and the seven exact artifact digests.

| Profile | Linked leaf VA | Direct incoming sites |
|---|---:|---:|
| Linux x86-64 | `0x237fd0` | 3 |
| Windows x86-64 | `0x140013950` | 3 |
| macOS x86-64 | `0x100009660` | 3 |
| Linux ARM64 | `0x248180` | 3 |
| Windows ARM64 | `0x140011d50` | 3 |
| macOS ARM64 | `0x100008e60` | 3 |
| Linux RV64GC | `0x4e200` | 3 |

The replay manifest records exact instruction bytes, addresses and
continuations for one direct call each from `quic_packet_finish`,
`quic_frames_out` and `quic_stream_frame`. The checker decodes the incoming
relative displacements, requires a target at the leaf's first byte and
checks the call and leaf ranges in file-backed RX regions. The checked
path has no stub, veneer, indirect dispatch, PLT or IAT call. The static
checks cover writable text-page mappings and writes from ELF IRELATIVE,
PE DIR64 and IAT, and Mach-O dyld rebase and bind records. The RV64 path
executes 22 instruction bytes. The first word includes `93 56` from SRLI.
The word fetch for the aligned compressed return includes `13 00` from
the following alignment NOP. The protected RV64 image spans 24 bytes.

Static ELF ET_EXEC profiles use slide zero. PE uses preferred image base
plus RVA, and the loader adds a common delta. Mach-O uses the linked VM
address, and dyld adds its slide. The profile requires a common page-aligned
slide with no address wrap, at 16 KiB for macOS ARM64 and 4 KiB for other
slide profiles. The rebase lemma preserves each relative target. The
continuation is the slid call address plus five on x86-64 and plus four on
ARM64 and RV64. Deployment supplies the live mapping and binding premises
listed above.

## Development replay

The independent source seal is commit
`0de9724efcbdbe5d853c1d455154d4fcbabc6605` in
`trusted/vput2-baseline-expected-0de9724/source.tar`, SHA-256
`7c2cef07230e7bf0ec0095d6785c532b5942ab3f6416abed105a334531ff05ca`.
The same directory contains `replay-55a6f1c.json`, SHA-256
`55a6f1cf87ac3c0a6a12770a5d8aa30164f3f7b10476acaadd2a3720eb7e739b`.

| ISA | Prior sealed tree under `trusted` | Expected archive SHA-256 |
|---|---|---|
| ARM64 | `put24-arm64-f237434/oleans` | `bc26f1bd18f1108fdbcdca2b7d3b9ab2bd4587c3e6fd84563a0f67abd4c91398` |
| x86-64 | `put24-x86-3a1ce9d/oleans` | `2e619f47143cd3202872646a6fbea8627f3d1451634dee3e73547328733fb1f8` |
| RV64GC | `put24-riscv64-4d891dd/oleans` | `95ee2f060506a502b037c098db063f8e2ef476fa2405a174fbbbe64267f9442e` |

Construct each `<expected-root>/<isa>` from its sealed
`<isa>-expected-oleans.tar.gz`, `varint-data.tar.gz` (SHA-256
`10dc711ea5d67ba311006492dfb9c05eab75fd82135c945f3432c5be824aaf69`), and the
unchanged `EthLib/Base` and ISA namespaces from the tree in the table. These
are `Arm64`, `X86`, or `LeanRV64D`, `Sail` and `Sail.olean`. The archives
contain the independently compiled statements, local semantic dependencies
and EthLib's pinned Varint module. Use the reviewed
[driver](../../tests/verification/check_vput2_baseline.py)
with read-only pins in a disposable offline worker. Trust includes the sandbox,
Python and format parsers, LLVM 23.1.5, assemblers and linkers, pinned ISA
and EthLib imports, and Lean 4.29.1 with its standard library and kernel checker.

```sh
python3 -B -I "$reviewed/tests/verification/check_vput2_baseline.py" \
  --seal "$seal" --seal-sha256 "$seal_sha256" --trusted "$expected_root" \
  --candidate "$candidate" --runners "$runners" --artifact-root "$artifact_root" \
  --lean-bin "$lean_bin" --objdump "$objdump" --nm "$nm"
```

The driver checks the semantic source and expected OLean digests, extracts
each Lean image, binds the seven runners, recompiles the proof dependencies,
checks declaration providers and definitional equality, audits the theorem
axioms and runs `leanchecker --fresh` on each ISA closure.

The immutable development run emitted seven validation records across three
fresh kernel replays. Every theorem audit reported only `propext`,
`Quot.sound` and `Classical.choice`. The development log
`quic_vput2_baseline/replay-immutable.log` has SHA-256
`0e836098d82f99537546d2548ce5027eee976d1b5bdf436c6127ad1d2bf788f9`.
The sealed reference passed six spot checks at 0, 63, 64, 255, 256 and 16383.

Deployment timing attestation, live loader and binding assurance, caller
precondition and disclosure assurance, independent Sail dispatch
correspondence, fresh upstream OLean build provenance and official isolated
CI against the exact registered runners remain open. Verification ticks remain
empty.
