# quic_get24 baseline registration

This L0 core leaf starts at the first linked instruction of `quic_get24` and
ends when it transfers control to the original caller continuation. The
[function contract](../reference/node.md#function-quic_get24) and the
[section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs)
apply to each row. The pinned reference is ETHLIB
`c8ebfeda63e6603abb6e4db4531f2888bc6b49ec` through the
[local byte-order adapter](../../lean/Reference/QuicGet24.lean).

| OS and ISA | Boundary | Registered theorem suffix | Expected type | Modeled instructions | Stack bytes |
|---|---|---|---|---:|---:|
| Linux x86-64 | ELF core | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicGet24X86Baseline.lean) | 10 | 8 |
| Windows x86-64 | PE core | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicGet24X86Baseline.lean) | 10 | 8 |
| macOS x86-64 | Mach-O core | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicGet24X86Baseline.lean) | 10 | 8 |
| Linux ARM64 | ELF core | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicGet24ARM64Baseline.lean) | 9 | 0 |
| Windows ARM64 | PE core | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicGet24ARM64Baseline.lean) | 9 | 0 |
| macOS ARM64 | Mach-O core | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicGet24ARM64Baseline.lean) | 9 | 0 |
| Linux RISC-V | ELF core | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicGet24RVBaseline.lean) | 10 | 0 |

All suffixes are under `Quic.Get24`, the proof ID is `equal`, and the
expected types apply [`Quic.Baseline.Equal`](../../lean/Proofs/Baseline.lean).
The x86-64 stack extent contains the incoming return address and the leaf uses
no storage below the incoming SP. All profiles require three readable bytes,
eight writable output bytes, and zero scratch bytes. The fixed-size signature
provides no separate capacity or size header. Every admitted execution succeeds
for all three-byte inputs and arbitrary prior output bytes. Therefore every
admitted invocation rules out `BUFFER_TOO_SMALL`, a nonzero return, and any
failure after the sole output store commits.

## Entry ownership and environment

| Premise | Who establishes it |
|---|---|
| Live, aligned, independently bounded input, output and ABI stack, with exclusive output access, separation from input, code and return storage, freedom from pending accesses and a valid continuation | Trusted enclosing core caller. Its only linked incoming edge in the recorded runners is the direct call in `quic_tls_feed`. The caller's private staged input/output and continuation establish the interface obligations under its own valid-stack and synchronization contract. The leaf theorem is conditional on these caller obligations. |
| Internal x86-64 register convention in all three OS profiles, with RDI/RSI inputs, RSP entry alignment and DF clear, plus a readable saved return PC and canonical accessible addresses and return target | Trusted core caller and platform. The platform uses the modeled x86-64-v1 user-mode regime on these addresses. If shadow-stack, instrumentation or control-flow enforcement changes RET behavior, the deployment must establish inert or model-consistent behavior, including its own backing storage and continuation rules. |
| ARM64 inner core convention in all three profiles, with X0/X1 inputs, aligned SP, current frame chain and X30 continuation | Trusted core caller and platform. The platform supplies the modeled little-endian Armv8-A user-mode regime and a valid continuation compatible with its return protection. The leaf preserves the modeled integer register file except X0 and X2–X4, preserves SP, and preserves the ambient state including SIMD, PSTATE, FPSR, TLS, trace and external state. |
| Linux RV64GC user profile, aligned SP and continuation, A0/A1 inputs, RA link, user privilege, little-endian byte order and stable untranslated effective addresses | Trusted Linux caller and platform under the [ordinary RAM boundary](../../lean/Models/RISCV64StableRAM.lean) and the [entry grants](../../lean/Models/QuicGet24RISCV64Entry.lean). The platform establishes stable mappings, access permissions and physical output separation across aliases, including the footprint of code, input and translation metadata. The leaf changes A0 and T0–T2, returns through RA, and preserves other modeled registers except PC/nextPC, plus the non-register state apart from the output bytes. |
| Coherent ordinary RAM with no MMIO, asynchronous unwinding or cancellation through the active call. Scheduling may interleave disjoint invocations and shared immutable inputs. Output cannot alias any active read or write via virtual mappings, DMA or OS-owned memory. On a weaker memory model, caller publication and acquire/release synchronize observers of a completed invocation. | Trusted caller and platform. The function performs plain accesses to the granted bytes, has no shared mutable bookkeeping, uses no synchronization algorithm and publishes no queued action. The shared footprint lemma excludes conflicting accesses under those leases. |
| Loaded executable region and direct call-site identity under the process load mapping. Loader selects the registered artifact, applies the admitted relocation regime, does not redirect the local call, and keeps the image and translated instruction view stable through return. | Trusted runtime loader and process/platform owner. The static checker supplies the coordinates, bytes, RX placement and relocation exclusions for the recorded file. The runtime owners establish that the live mappings and instruction-cache visibility match it. |
| Correct pinned ISA semantics, pinned decode correspondence, language/toolchain and proof checker | Reviewed external imports and verification tools. ARM64 uses the pinned decoder. x86-64 uses the independently reviewed [LLVM23 decode correspondence](../../tests/verification/get24-x86_64-llvm23.json) to the pinned x86 semantics. RV64 uses the Sail decoder, with the independently reviewed [restricted dispatcher boundary](quic-get24-riscv64-dispatch.md) on the reached cases. |

The exact [ISA model pins](../models/isa.md) and [ARM64 model pin](../models/arm64.md) are shared with the other verified code.

The register and memory frames apply to the reached execution. ARM64 and RV64
fetch the verified image in the model. The x86 model decodes a bounded view of
the loaded image and the expected instruction spans account for actual
architectural instruction fetches. The x86 frame preserves every modeled
integer register except RAX/RCX/RSP, the modeled SIMD/MMX state, full MXCSR,
segment bases and DF. Arithmetic flags and undefined-bit oracle consumption
are permitted by the core ABI. Unmodeled hardware state and behavior require
the ISA and platform boundary above. RV64 starts at a 4-byte-aligned address.
The Sail word fetch at offset 28 includes the compressed return at offset 30,
which itself uses a two-byte fetch. Thus the conservative fetch footprint is
32 bytes even though the reusable entry grant also describes the alternative
word-aligned fetch case.

The reached decoded operations consist of three byte loads, shifts and ORs,
one ordinary store, status zeroing and a return. Fetch completeness and the
ordinary-operation classification exclude outbound calls, sizing, native
adapters, allocation, release, transfer, suspension, OS operations, callbacks,
acknowledgments and queues within the verified boundary. The ordinary borrowed
input and output can be reused on return. There are no retained descriptors,
pending access, cancellation paths, completion deliveries or integration
protocols in this leaf. No eventual OS completion, retries or locks are
required. The platform must allow forward instruction retirement. The proof's
instruction counts place no bound on scheduling or wall-clock time.

## Confidentiality and timing profiles

Entry PC, actual call and continuation addresses, buffer addresses, initial SP,
fixed sizes, OS/ISA profile and allowed public machine history are public. The
three input bytes are private until the permitted disclosure to the recipient
of the output. All eight output bytes are defined by the specified
little-endian encoding of the same value. The five high bytes are zero, the
status is always zero, and no padding, prior output contents or stack data are
included in the result. The caller-saved temporary register values can carry
input-derived bits to the same trusted recipient allowed to read the result.
The external caller owns buffer preparation, when it invokes the leaf and how
it uses the disclosed value. Those operations must respect the caller's
confidentiality policy. The proof fixes the reached public fetch and data
addresses, sizes, architectural instruction count and return continuation.

The named timing assumption is data-independent latency for the reached
instruction classes under fixed public environment history and ordinary RAM.
For each profile, the target owner supplies evidence for the selected CPU and
settings before claiming timing qualification.

| Profiles | Reached classes for the target owner to qualify |
|---|---|
| Linux, Windows and macOS x86-64 | The deployer and hardware supplier establish value-independent timing for MOVZX, fixed-immediate SHL, register OR/XOR, ordinary aligned MOV store and RET including the stack load and the applicable return-protection mode. |
| Linux, Windows and macOS ARM64 | The deployer and hardware supplier establish value-independent timing for LDRB, UBFM, shifted ORR, aligned STR, MOVZ and RET. Where DIT is the justification, the platform establishes the instruction coverage, enables DIT before entry and keeps it active through the return. |
| Linux RV64GC | The deployer and hardware supplier establish value-independent timing for LBU, C.SLLI, OR, aligned SD, C.LI and C.JR on the selected implementation. RV64GC identifies the instruction set used by the proof. |

Under that environment contract the duration is a function of public events
and public machine state, and equal public invocations have equal modeled
duration. This excludes independent claims about speculation, contention,
physical side channels or unqualified microarchitectures. There is no target
timing attestation for the recorded development runners.

## Linked build and validation

The exact development runners are from
`7d5272ad010aab389b9b1106f53bb5942b01881c` with asm-crypto
`6df4597fa0c3584d5eef4f89cbc647797316853d`. The externally sealed
`trusted/artifacts-7d5272a/runners.json` SHA-256 is
`8c834fe1ca50eaf11032aac7e38162440cebad7a25e67f3e9751d0f55748e0ce`.

| Target | Linked leaf VA | Linked call VA |
|---|---:|---:|
| Linux x86-64 | `0x238070` | `0x23e2c0` |
| Windows x86-64 | `0x1400139f0` | `0x140019c40` |
| macOS x86-64 | `0x100009700` | `0x10000f950` |
| Linux ARM64 | `0x248240` | `0x24dfc8` |
| Windows ARM64 | `0x140011e10` | `0x140017b98` |
| macOS ARM64 | `0x100008f20` | `0x10000eca8` |
| Linux RV64 | `0x4e2a0` | `0x52f8a` |

The mapping is `actual VA = linked VA + slide`, with one page-aligned slide
for the relevant text ranges, no address wrap, and RX immutable code. Static
ELF ET_EXEC uses zero slide. PE uses preferred image base plus RVA as the
linked VA and applies the image loader's delta. Mach-O uses the recorded section VA
and the dyld slide. The checked direct call displacement targets the first byte
under this mapping. The Lean rebase lemma preserves that address under the
common slide. The continuation is `actual call + 5` for x86-64 and
`actual call + 4` for ARM64 and RV64. The linked caller is an external
boundary. Its broader execution is subject to its own contract.

The [replay driver](../../tests/verification/check_get24_baseline.py) is the
entry point for a CI worker with independently configured read-only pins. It
requires the exact artifact roster, the reviewed semantic source digests,
complete prior olean trees plus the new expected-only oleans, and the ELF, PE,
Mach-O and LLVM checking tools. It generates the reference image bytes
directly from the pinned Lean definitions, compares all linked forms and
direct incoming edges, freshly compiles the candidate proof modules, checks
the declaration providers and definitional equality of the expected types,
audits every theorem's axiom closure and invokes the pinned Lean
`leanchecker --fresh`. The runner records function, proof ID, ISA, OS/boundary,
theorem and exact build digest. Its sandbox, Python and Lean installation,
LLVM 23.1.5, assembler/linker and format parsers are in the trust inventory.
The worker's artifact manifest and external seal digest must come from
reviewer-controlled configuration. Assemble the expected tree by unpacking
each expected-only archive over its matching prior sealed olean tree in
`<expected-root>/<isa>`. Run the worker with the reviewed checkout and
externally supplied paths and digests.

```sh
python3 -B -I "$reviewed/tests/verification/check_get24_baseline.py" \
  --seal "$seal" --seal-sha256 "$seal_sha256" --trusted "$expected_root" \
  --candidate "$candidate" --runners "$runners" --artifact-root "$artifact_root" \
  --lean-bin "$lean_bin" --objdump "$objdump" --nm "$nm"
```

Development evidence uses sealed expected source commit
`c3edd784186c66bb9aeb2b0c11cac0256ae9f5d1` and the independently frozen
`trusted/get24-baseline-expected-c3edd78/source.tar` SHA-256
`20deb2e642e0c54f109909b2b5045f61e689d639cad44fa7c28eda543d51f0f6`.
The frozen replay manifest in the same directory is `replay-f38e9f0.json`
with SHA-256 `f38e9f08efdedac708df15372a15bc4a4a9c97eebc415aa13b1373534564ac96`.
It pins the merged olean trees, checker sources and linked caller coordinates.

| ISA | Prior sealed tree | SHA-256 of the expected-only olean archive |
|---|---|---|
| ARM64 | `get24-arm64-17eed52/oleans` | `de63ef2a71320bfade9f0f867382973ee0914e77724e453f43e5993248d6dd67` |
| x86-64 | `get24-x86-d56ba28/oleans` | `5bcb4fe00ac58f8ee0af2f40e0e75cf348d8a495526a72f598d743c6959d55a0` |
| RV64 | `get24-riscv64-734d73f/oleans` | `e5fc66e2e82c6e4a43df46fa6f22ffb91bc0a3639935ee6ad8710b8534614863` |

Development replay checked the exact statement and declaration provider for
all seven targets, found only `propext`, `Classical.choice` and
`Quot.sound`, and freshly kernel-replayed all three ISA proof closures.
The exact linked byte and direct caller checks passed for all seven sealed
runners. The end-to-end driver also rebuilt the proof dependencies before
replaying in a separate clean environment. Its `replay-clean.log` contains
seven validation records and has SHA-256
`6b894635d8f614ea1427aa71772c4541d8867e387643f2a2278f28f6ff936c12`.
The isolated Linux x86-64 ABI and byte-order vectors passed against the
`7d5272a` object, with `linux-x86-runtime.log` SHA-256
`c639397662f1552d6afc6ea340e7f59d47e8993ada0642e27b81e7eeb44e0552`.
With previously checked dependencies, the independent replay logs have the
following SHA-256 digests.

| ISA | Replay log SHA-256 |
|---|---|
| ARM64 | `a1ff4c7483670e6f59f05d6abe39c82d0cb4142007cb7c512cdcdb5b9ee3438e` |
| x86-64 | `54a6655f8747be734af2052f28b0b70e053d40c084a03d79706f9fc1fb2f91b1` |
| RV64 | `0d90f7a8080d0670aae6d7bb2f80c54937845801d5a2bdc022dba1efb2795e36` |

The official CI run, deployment timing qualification and runtime loader
assurance are open. The reference verification tick cells
remain empty.
