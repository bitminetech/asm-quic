# quic_put16 baseline registration

The L0 core boundary begins at the first linked instruction and ends at the
original caller continuation. It implements the [function contract](../reference/node.md#function-quic_put16)
under the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs).
The [Lean byte-order adapter](../../lean/Reference/QuicPut16.lean) uses EthLib
at `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`.

| OS and ISA | Boundary | Theorem suffix | Expected type | Instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicPut16X86Baseline.lean) | 5 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicPut16X86Baseline.lean) | 5 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicPut16X86Baseline.lean) | 5 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicPut16ARM64Baseline.lean) | 7 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicPut16ARM64Baseline.lean) | 7 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicPut16ARM64Baseline.lean) | 7 | 0 |
| Linux RV64GC | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicPut16RVBaseline.lean) | 7 | 0 |

The proof ID is `equal` and all theorem names are under `Quic.Put16`.
Each expected type applies [`Quic.Baseline.Equal`](../../lean/Proofs/Baseline.lean)
to the [Put16 requirements](../../lean/Expected/QuicPut16Contract.lean).
Every admitted execution returns zero and writes the low 16 bits of the
input in big-endian order. The fixed-size signature uses eight readable bytes,
two writable bytes, and zero scratch bytes. It has no size or capacity header.
The prior output bytes and all 64 input bits are arbitrary. Success at this
capacity rules out `BUFFER_TOO_SMALL` and any nonzero return, including after
either output byte commits.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| Initialized eight-byte input and writable non-executable output with independently established extents, both eight-byte aligned and live through return. The output is exclusive and disjoint from input, code, constants and return storage, including physical aliases, DMA and pending OS accesses. | Trusted core caller supplies the leases. The shell and platform supply committed ordinary memory and its mapping, permissions and lifetime. The three linked TLS callers stage values in disjoint aligned stack slots under their valid-stack contracts. Their broader execution, including propagation of their own effects, is subject to their own contracts. |
| Stable coherent ordinary RAM. Invocation and return proceed without asynchronous unwind, cancellation, reclamation or MMIO. Concurrent invocations may share immutable input under the same lease discipline. | Caller and platform exclude conflicting accesses and keep the borrowed storage live. Caller synchronization supplies the required publication and acquire/release ordering on weakly ordered machines. |
| x86-64 core entry uses RDI/RSI, DF clear, RSP equal to 8 modulo 16, an eight-byte readable saved continuation and canonical addresses. The return pops exactly eight bytes from RSP. | Caller and platform establish the internal x86-64-v1 convention and accessible addresses. The Windows native boundary establishes the MS ABI before adapting to the internal convention. The platform establishes RET behavior consistent with the model under any shadow-stack, control-flow protection or instrumentation in use. |
| ARM64 core entry uses X0/X1, 16-byte-aligned SP, preserved frame chain and X30 holding the original aligned continuation. | Caller and platform establish little-endian Armv8-A execution, committed storage and model-compatible RET behavior. |
| Linux RV64GC core entry uses A0/A1, aligned SP, RA holding the original halfword-aligned continuation, little-endian user execution, and word-aligned entry PC. | Caller and platform establish the [stable ordinary RAM contract](../../lean/Models/RISCV64StableRAM.lean) and [entry grants](../../lean/Requirements/QuicPut16RISCV64Scoped.lean), including stable address translation, protected page-table and read/fetch footprints, and physical output separation. |
| Loaded executable and continuation identity under the registered mappings. Actual instruction bytes and architectural instruction view stay stable until return. | The loader and process/platform owner establish the runtime obligation. Static evidence below fixes file identity, mapping, bytes and relocation exclusions. |
| Pinned semantics and decoding describe the reached machine operations. | The platform and model owners establish hardware correspondence to the [ARM64](../models/arm64.md) and [x86/Sail RV64](../models/isa.md) pins. ARM64 uses its pinned decoder. x86 uses the [LLVM23 decoder correspondence](../../tests/verification/put16-x86_64-llvm23.json) with the pinned semantics. RV64 uses Sail fetch/decode with a restricted dispatcher for LWU, C.SRLI, SB, LBU, C.LI and C.JR. Correspondence to the full Sail dispatcher for these reached cases is a trusted premise. |

The leaf issues only ordinary loads, ALU operations, stores and its return.
The complete reached instruction lists have no callees, adapters, dispatch,
allocation, ownership transfers, callbacks, OS actions, queue entries or
retained resources. All borrowed memory can be reused on return. The
instruction counts require forward retirement under the platform contract
and place no bound on scheduling or elapsed time. There is no polling, retry,
lock or OS-completion dependency.

x86-64 reads four input bytes, writes the output with a single two-byte store,
and reads the eight-byte return word. Its leaf frame preserves the general
registers except RAX, RCX and RSP. The reached scalar instructions preserve the
modeled SIMD/MMX state, MXCSR, segment state and DF. Arithmetic flags and
undefined-bit oracle consumption are allowed by the core ABI. ARM64 and RV64
read four input bytes, write the first output byte, read the first input byte,
and write the second output byte. ARM64 preserves its modeled state except X0,
X2, PC and the output bytes. RV64 preserves the modeled registers except A0,
A2, PC and nextPC, and preserves the modeled non-register state apart from
the output bytes. The RV64 reached instruction image has 22 bytes. The final
aligned Sail word fetch includes the low two bytes of the following
`0x00000013` alignment NOP, giving a 24-byte protected fetch span. The NOP
does not retire.

## Confidentiality and timing

Entry and continuation addresses, buffer addresses, SP, fixed sizes, profile,
and allowed public machine history are public. The input is potentially
secret. The two written bytes are the permitted disclosure and status is always
zero. The checked architectural projection fixes the instruction and data
addresses, widths, count and return under the public inputs. The trusted
caller owns preparation, invocation timing and output handling.

On x86-64 the four-byte load and 16-bit rotate leave input bits 16–31 in ECX's
upper half. The core register file is within the trusted caller boundary.
The caller and platform have to keep those temporary register bits within
that boundary, including through any register snapshots or later propagation.
Only the two output bytes may cross the disclosure boundary. No enclosing
TLS caller confidentiality proof is supplied by the leaf registration.

For each selected machine and fixed public environment history, the
deployer and hardware owner establish value-independent timing for ordinary
RAM and the listed reached forms. The Lean timing model charges public
instruction and memory-access events, including return. It gives equal
duration on equal public invocations under that assumption.

| Profiles | Timing coverage required |
|---|---|
| Linux, Windows and macOS x86-64 | MOV load/store, fixed-count ROL, XOR and RET, including return protection and the return-address load |
| Linux, Windows and macOS ARM64 | LDR, LDRB, UBFM, STRB, MOVZ and RET. If relying on DIT, establish coverage and keep DIT enabled through return. |
| Linux RV64GC | LWU, C.SRLI, SB, LBU, C.LI and C.JR on the selected implementation |

The public trace does not measure performance or establish other physical
channels. No timing attestation has been supplied for the recorded runners.

## Linked artifacts

The sealed runner manifest is `trusted/artifacts-7d5272a/runners.json`, SHA-256
`8c834fe1ca50eaf11032aac7e38162440cebad7a25e67f3e9751d0f55748e0ce`.
It records asm-quic `7d5272ad010aab389b9b1106f53bb5942b01881c`, asm-crypto
`6df4597fa0c3584d5eef4f89cbc647797316853d`, build inputs and the seven
runner digests.

| Profile | Linked leaf VA | Direct incoming sites |
|---|---:|---:|
| Linux x86-64 | `0x238040` | 25 |
| Windows x86-64 | `0x1400139c0` | 25 |
| macOS x86-64 | `0x1000096d0` | 25 |
| Linux ARM64 | `0x248200` | 25 |
| Windows ARM64 | `0x140011dd0` | 25 |
| macOS ARM64 | `0x100008ee0` | 25 |
| Linux RV64GC | `0x4e260` | 25 |

In each runner the checker decodes 11 calls from `quic_client_hello`, 11 from
`quic_server_hello` and three from `quic_server_flight`. Each displacement
targets byte zero of the leaf directly. The path crosses no intermediate
veneer, PLT/IAT entry or stub. The protected ranges include every direct call
instruction and the entire reached leaf fetch image. The static checker checks
file-backed RX placement, writable page exclusions and the supported ELF
IRELATIVE, PE DIR64 and IAT, and Mach-O dyld rebases/bind tables against those
ranges. The replay manifest records every site, exact call bytes and
continuation.

In the recorded static ELF ET_EXEC builds the slide is zero. The PE link VA is
preferred image base plus RVA, and Windows establishes actual VA by applying
the image load delta. The Mach-O VA is the recorded VM address and dyld
supplies its slide. Loader and platform owners establish a common slide aligned
to the applicable OS page size, no address wrap, unchanged text, coherent
instruction-cache visibility and preserved local call binding for the live
process. The Lean rebase lemma carries each checked relative displacement to
the actual entry. The continuation is actual call PC plus five for x86-64 or
plus four for ARM64 and RV64.

## Development replay

The independent expected source seal is commit
`f830c3fcb56ab02f6605dde0609a45cf1bfc7f6a` in
`trusted/put16-baseline-expected-f830c3f/source.tar`, SHA-256
`e33702bc6e17f4f221c3954a701483b18008a5cc902606817f7439ca11886a7e`.
That directory also contains the independent replay manifest
`replay-b637b7e.json`, SHA-256
`b637b7e1fba7438da6ae0cf66d1b42c2cb106615f2f0231ecb5dc887bb9fd3cd`.

| ISA | Prior sealed olean tree | Expected-only olean archive SHA-256 |
|---|---|---|
| ARM64 | `put24-arm64-f237434/oleans` | `f8d4f6b1a1d657b756560ca97709302dfc1141471efd1577724708303f9583e7` |
| x86-64 | `put24-x86-3a1ce9d/oleans` | `2c87c2f6ffb32b4dcedb44bd85fafa84d52759040e0a1ec767c070fc0906b208` |
| RV64GC | `put24-riscv64-4d891dd/oleans` | `8254a3c454c380b20aecf52fb9e1c6895485c743b4d62ad47f7c42dd3e4fca4a` |

Prepare an independently controlled expected tree by unpacking
`<isa>-expected-oleans.tar.gz` over the corresponding prior sealed tree in
`<expected-root>/<isa>`. Use the reviewed [replay driver](../../tests/verification/check_put16_baseline.py)
in an isolated offline worker with the pinned read-only tools and inputs.
The trust inventory includes the sandbox, Python and format parsers, LLVM
23.1.5 decoder and extraction tools, assemblers and linkers, pinned upstream
models and EthLib, and Lean 4.29.1 with its standard library and kernel checker.

```sh
python3 -B -I "$reviewed/tests/verification/check_put16_baseline.py" \
  --seal "$seal" --seal-sha256 "$seal_sha256" --trusted "$expected_root" \
  --candidate "$candidate" --runners "$runners" --artifact-root "$artifact_root" \
  --lean-bin "$lean_bin" --objdump "$objdump" --nm "$nm"
```

The driver extracts the expected image in the sealed Lean environment, binds
the seven runners, recompiles the scoped dependencies and baseline proofs,
and checks the theorem providers and definitional equality of each expected
type. It audits the axiom closures and runs `leanchecker --fresh` on all
three ISA closures. Records identify the function, proof ID, OS, ISA, boundary
and exact artifact digest.

The development replay produced seven validation records. All three proof
closures passed fresh kernel replay. The seven theorem audits found only
`propext`, `Quot.sound` and `Classical.choice`. The log
`quic_put16_baseline/replay-final.log` has SHA-256
`5a6875145789708f893f3b2eb28c3c09d3fe3b8b9a451e017c4c95c0fc44be74`.
The sealed Lean reference vectors and the isolated Linux x86-64 test of all
65,536 low 16-bit patterns passed. The latter uses the `7d5272a` object with
nonzero high bits and checks the output, status and adjacent canary bytes.
The `linux-x86-runtime.log` in the same directory has SHA-256
`1b6bc77f7f6936d084be08f645ea7532adde9d488971b4c6d30d4945b4d4d80f`.

Deployment timing attestation, runtime loader and caller assurance, and the
official isolated CI run against its exact runners remain open. Verification
tick cells remain empty.
