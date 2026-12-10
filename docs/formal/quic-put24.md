# quic_put24 baseline registration

The L0 core boundary starts at the linked leaf entry and ends at the original
caller continuation. It implements the [function contract](../reference/node.md#function-quic_put24)
under the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs).
The [Lean reference](../../lean/Reference/QuicPut24.lean) adapts EthLib
`ByteOrder` at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

| OS and ISA | Boundary | Theorem suffix | Expected type | Instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicPut24X86Baseline.lean) | 10 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicPut24X86Baseline.lean) | 10 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicPut24X86Baseline.lean) | 10 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicPut24ARM64Baseline.lean) | 8 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicPut24ARM64Baseline.lean) | 8 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicPut24ARM64Baseline.lean) | 8 | 0 |
| Linux RV64GC | ELF core | `RISCV64Entry.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicPut24RVBaseline.lean) | 8 | 0 |

The proof ID is `equal` and the common namespace prefix is `Quic.Put24`.
Each expected type applies [`Quic.Baseline.Equal`](../../lean/Proofs/Baseline.lean)
to the [profile requirements](../../lean/Expected/QuicPut24Contract.lean).
Every admitted entry has eight readable bytes, three writable bytes, zero
scratch bytes and no size header. All input values and prior output byte
values are admitted. The reference fixes the output as the low 24 input bits
in big-endian order. Every execution returns zero, which rules out
`BUFFER_TOO_SMALL` at this capacity and rules out failure after any store.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| Eight initialized readable input bytes and three writable non-executable output bytes with independent extents and eight-byte-aligned base addresses. Output remains exclusive and disjoint from input, text, return storage and pending accesses, including physical mappings and DMA. | Trusted core caller supplies the leases. The shell and platform supply accessible ordinary RAM, permissions and lifetime through return. |
| Memory stays coherent. Invocations retire without asynchronous unwind, cancellation, physical alias writes, reclamation or MMIO. Concurrent invocations may share immutable input. | Caller and platform exclude conflicting accesses. The caller supplies synchronization for publication and reuse, including acquire/release ordering on weakly ordered systems. |
| x86-64 core entry uses RDI/RSI, DF clear, RSP equal to 8 modulo 16 and an eight-byte readable saved continuation. Accessed addresses and the continuation are canonical. The return pops eight bytes. | Caller and platform establish the x86-64-v1 core convention. The Windows shell owns the native MS ABI boundary before entry into the internal core convention. The platform establishes model-compatible RET, including shadow-stack or control-flow protection in use. |
| ARM64 core entry uses X0/X1, SP aligned to 16 bytes and X30 holding the original aligned continuation. The code mapping contains the full eight-word image. | Caller and platform supply the link, committed storage, little-endian Armv8-A execution and model-compatible RET with any return protection in use. |
| Linux RV64GC core entry uses A0/A1, SP aligned to 16 bytes, RA holding the original halfword-aligned continuation and a word-aligned entry PC. Fetch grants include the terminal padding bytes. | Caller and platform establish little-endian user execution, the [stable ordinary RAM boundary](../../lean/Models/RISCV64StableRAM.lean) and [entry grants](../../lean/Requirements/QuicPut24RISCV64Entry.lean), including stable translation, protected read/fetch and page-table footprints, and physical separation of the three destination bytes. |
| Loaded call and leaf bytes are identical to their checked executable ranges. Actual instruction view and direct branch binding stay stable through return. | Loader and process/platform owner supply the runtime mapping, permissions, slide and coherence. |
| Reached instruction semantics and observation projection correspond to hardware. | Platform and model owners establish correspondence with the [ARM64](../models/arm64.md) and [x86/Sail](../models/isa.md) model pins. The x86 restricted decoder relies on the [reviewed LLVM 23 mapping](../../tests/verification/put24-x86_64-llvm23.json). The RV64 Sail dispatcher covers the reached compressed load, SRLI, SB, compressed LI and compressed JR forms. Correspondence between that restricted dispatcher and full Sail remains a named model premise. |

The fixed path executes a load, register operations, three byte stores, and
a return. It has no callees, effects outside ordinary RAM, allocation,
ownership transfers, callbacks, queues or retained resources. Borrowed
storage may be reused on return under the caller's lease. The leaf has no
lock, retry, polling or OS completion dependency. Its instruction bound
assumes forward retirement under the platform contract.

The x86-64 leaf reads the full input and the eight-byte return word. It
preserves the modeled general registers aside from RAX, RCX and the return
pop on RSP, and preserves the segment bases, SIMD/MMX state, MXCSR and DF.
Arithmetic flags and undefined-bit oracle use follow the core ABI. ARM64
reads four input bytes. Its exact-state guarantee covers the three stores,
X0, X2, X3 and the return PC. RV64 reads eight input bytes. Its register
frame allows updates to A0, A2, T0, PC and nextPC, and its physical memory
frame allows writes to exactly the three output bytes. The modeled
non-register choice, tag, cycle and Sail output fields are preserved.

RV64 reaches 26 instruction bytes. The aligned first fetch reads the
compressed load and the first two bytes of the following instruction. Each
32-bit instruction starting at an address equal to 2 modulo 4 fetches two
halfwords. The compressed LI at offset 22 fetches one halfword. The aligned
return at offset 24 fetches a word including bytes `13 00` from the alignment
NOP. The protected span is 28 bytes and the NOP lies after the return.

## Confidentiality and timing

The public data are the profile, fixed sizes, entry and continuation, input
and output addresses, SP and the allowed public machine history. The input is
potentially secret. The permitted disclosure is the three written bytes. The
status is zero. The projection fixes architectural control, addresses,
widths and instruction counts under equal public inputs. The external caller
owns preparation, invocation timing and result use. It also keeps temporary
register values inside the trusted core boundary. RCX on x86-64 and A2 on
RV64 contain the full loaded input. X2 on ARM64 contains the low 32 bits.
The caller must handle these values and other temporary bits consistently
with the disclosure policy, including register snapshots and propagation.

The timing model charges for public fetch and data-access events, including
the x86-64 return load, plus public retirement cost. It proves equal modeled
duration at equal public keys and fixed environment history. The deployer
and hardware owner must establish that the selected machine implements this
value-independent cost contract for ordinary RAM and each reached form.

| Profiles | Timing coverage required |
|---|---|
| Linux, Windows and macOS x86-64 | MOV, fixed-count SHR, XOR and RET, including return protection and the return-address load |
| Linux, Windows and macOS ARM64 | LDR, UBFM, STRB, MOVZ and RET. A DIT-based attestation must establish instruction coverage and keep DIT enabled through return. |
| Linux RV64GC | C.LD, SRLI, SB, C.LI and C.JR on the selected implementation |

## Linked artifacts

The development runner manifest is `trusted/artifacts-158ad9f/runners.json`,
SHA-256 `b3840dc9af260a6e94a28f640904741f9434a198e1304e1805653dc949b41c3a`.
It records asm-quic `158ad9f13fbc24a6a380f4130a2a889a29ba3cb8`, asm-crypto
`6df4597fa0c3584d5eef4f89cbc647797316853d`, build inputs, tool digests and the
seven exact artifact digests.

| Profile | Linked leaf VA | Direct incoming sites |
|---|---:|---:|
| Linux x86-64 | `0x238050` | 7 |
| Windows x86-64 | `0x1400139d0` | 7 |
| macOS x86-64 | `0x1000096e0` | 7 |
| Linux ARM64 | `0x248220` | 7 |
| Windows ARM64 | `0x140011df0` | 7 |
| macOS ARM64 | `0x100008f00` | 7 |
| Linux RV64GC | `0x4e280` | 7 |

Each runner has three direct calls from `quic_cert_message` and one each
from `quic_cv_message`, `quic_client_hello`, `quic_server_hello` and
`quic_server_flight`. The checker compares each encoded displacement with
the leaf's first byte, rejects unexpected direct edges into the protected
span, and verifies that the call and leaf bytes are file-backed RX.
The checked path has no veneer, PLT/IAT entry, stub or indirect dispatch.
The static binding excludes writable text-page mappings and overlapping ELF
IRELATIVE, PE DIR64 and IAT, and Mach-O dyld rebase and bind writes. The
replay manifest records the exact call addresses, bytes and continuations.

The static ELF ET_EXEC profiles have slide zero. The PE linked address is
preferred image base plus RVA and the process loader supplies one image
delta. The Mach-O link coordinate is its VM address and dyld supplies its
slide. The profile requires a page-aligned common slide, 16 KiB for macOS
ARM64 and 4 KiB for the other modeled slide profiles, with no address wrap.
The rebase lemma preserves each direct displacement under that slide.
Continuations are actual call address plus five on x86-64 and plus four on
ARM64 and RV64. Live loader identity, unchanged text, coherent instruction
view and valid continuation mappings remain runtime premises.

## Development replay

The independent source seal is commit
`a5f49d25cddea0bff3410b3a55bc7b89c9167808` in
`trusted/put24-baseline-expected-a5f49d2/source.tar`, SHA-256
`fe7f2a803a5a2e842effb4688f0633e411cc89fad56b44781e94aa31c63a36ef`.
The same directory contains `replay-56f6127.json`, SHA-256
`56f61274a17edfe94b21bae1894f26c9fd257e922ba13545b0a45e4cef5ef366`.

| ISA | Prior sealed model tree | Expected archive SHA-256 |
|---|---|---|
| ARM64 | `put24-arm64-f237434/oleans` | `185d91c8bf675a9cc82020466a67048678fecaf2df93d8f6db7ae87d0e4606be` |
| x86-64 | `put24-x86-3a1ce9d/oleans` | `b6b2f82da278ac472a5d6e4cca922ae6bb4a04ee9441fbfb95220d22f59f55ff` |
| RV64GC | `put24-riscv64-4d891dd/oleans` | `e92a5c438bfa715954ad42e300925242507364e6fbac70a3ae53a1bd78211571` |

Construct each expected tree under `<expected-root>/<isa>` from its sealed
`<isa>-expected-oleans.tar.gz` plus the unchanged `EthLib` and ISA namespace
directories from the indicated prior tree. These are `Arm64`, `X86`, or
`LeanRV64D`, `Sail` and `Sail.olean` on RV64. The archives contain the
independently compiled local Expected, Models, Requirements, Reference and
shared Baseline modules. Use the reviewed [driver](../../tests/verification/check_put24_baseline.py)
in a disposable offline worker with read-only pins. Trust includes the
sandbox, Python and format parsers, LLVM 23.1.5, assemblers and linkers,
pinned ISA and EthLib imports, and Lean 4.29.1 with its standard library
and kernel checker.

```sh
python3 -B -I "$reviewed/tests/verification/check_put24_baseline.py" \
  --seal "$seal" --seal-sha256 "$seal_sha256" --trusted "$expected_root" \
  --candidate "$candidate" --runners "$runners" --artifact-root "$artifact_root" \
  --lean-bin "$lean_bin" --objdump "$objdump" --nm "$nm"
```

The driver checks the semantic source and expected olean digests, extracts
each Lean image, binds the seven runners, recompiles the proof dependencies,
and verifies actual theorem providers and definitional equality to the
sealed expected types. It audits the axioms and runs `leanchecker --fresh`
on each ISA closure.

The development run against the immutable manifest and reconstructed
expected trees emitted seven validation records. All three ISA closures
passed fresh kernel replay. The seven theorem audits reported only
`propext`, `Quot.sound` and `Classical.choice`.
The log `quic_put24_baseline/replay-immutable.log` has SHA-256
`803363bc209d11f4587c3da1fc4b68559a585aeb5800463fb6539b6d4c86bdb6`.
All five [Lean reference vectors](../../tests/lean/QuicPut24Vectors.lean)
passed using the sealed reference module.

Deployment timing attestation, runtime loader assurance, caller
precondition and disclosure assurance, independent Sail dispatch correspondence,
pinned upstream olean build provenance and official isolated CI against the
exact registered runners remain open. Verification ticks remain empty.
