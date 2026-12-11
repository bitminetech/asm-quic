# RFC 9002 ACK growth suppression

The four-argument `quic_cc_acked` reads an aligned, public
`window_underused` word. A nonzero value returns success with the whole
state preserved. Zero applies the recovery threshold, slow start, and
integer-byte congestion-avoidance rules in the original NewReno transition.
The ACK caller must capture its application-data or flow-control evidence
before changing bytes in flight and pass the resulting word to every
invocation in the batch. [RFC 9002 §7.8](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.8)
and [Appendix B.5](https://www.rfc-editor.org/rfc/rfc9002.html#name-on-packets-acknowledged)

The assembly checkpoint `84fe9a96615c3641253e70e4f898a72b45ea215a`
passes an initialized zero from the ACK caller's otherwise idle RTT-delay
slot. This preserves the previous caller behavior while the sender
observations and pre-ACK producer are developed.

## Registered Section 8 development baseline

The required theorem is `Quic.CCAckedRFC.<ISA>.<os>_equal`. Each
statement instantiates the [shared Section 8 baseline](../../lean/Proofs/Baseline.lean)
with the four-argument reference, actual fetched execution, and linked
entry and continuation. The local [recovery specification](../reference/recovery.md#function-quic_cc_acked)
and [RFC reference](../../lean/Reference/QuicCCAckedRFC.lean) supply
the operation. ETHLIB `c8ebfeda` has no corresponding recovery leaf.

| ISA and boundary | Linked entry | Expected |
| --- | ---: | --- |
| x86-64 Linux ELF/core | `0x240f90` | [LinuxExpected](../../lean/Expected/QuicCCAckedRFCX86_64Baseline.lean) |
| x86-64 macOS Mach-O/core | `0x1000126e0` | [MacosExpected](../../lean/Expected/QuicCCAckedRFCX86_64Baseline.lean) |
| x86-64 Windows PE/core | `0x14001c9d0` | [WindowsExpected](../../lean/Expected/QuicCCAckedRFCX86_64Baseline.lean) |
| ARM64 Linux ELF/core | `0x2514a0` | [LinuxExpected](../../lean/Expected/QuicCCAckedRFCARM64Baseline.lean) |
| ARM64 macOS Mach-O/core | `0x100012280` | [MacosExpected](../../lean/Expected/QuicCCAckedRFCARM64Baseline.lean) |
| ARM64 Windows PE/core | `0x14001b170` | [WindowsExpected](../../lean/Expected/QuicCCAckedRFCARM64Baseline.lean) |
| RV64GC Linux ELF/core | `0x55db0` | [LinuxExpected](../../lean/Expected/QuicCCAckedRFCRISCV64Baseline.lean) |

### Entry and runtime premises

The fourth buffer is aligned and readable for eight bytes through return.
All three read-only buffers may alias. The state view is exclusive and
disjoint from all three inputs and the leaf and caller code. The x86-64
return slot is readable and separate from state. RISC-V uses stable Linux
user mappings and physical separation of the window from scoped inputs,
code, and translation structures. The loader supplies immutable executable
bytes under the registered slide and alignment. The premises cover the
initialized argument and return state. Establishing them in the enclosing
ACK path and validating runtime loader mappings are caller and integration
obligations.

### Frame and observations

All code fetches, data-read and data-write addresses, and final memory are
modeled. Suppression reads the flag and, on x86-64, the return slot. Growth
and error paths reuse the byte-identical original body. The only possible
write is the eight-byte window. The leaf borrows the four argument buffers,
uses no output or scratch buffer, makes no calls, and creates no resources,
effects or pending accesses. The caller provides serialization. The retired
instruction bounds are 803 on x86-64 and 642 on ARM64 and RV64GC.

The public agreement includes the input and state addresses, their values,
the code base, and the x86-64 return-slot address. The trace and duration
theorems use public state and a fixed cost per instruction and observation.
Hardware timing, speculation and cache behavior are outside this model.
RISC-V uses the same fail-closed Sail dispatcher as the historical proof.

### Linked images

The linked runner manifest at `trusted/artifacts-84fe9a9/runners.json` has
SHA-256 `c184cad9b9665a462b5ab492859438a645b338481ef0b0f6f3fdd9474f36df41`.
The independent image and edge check included internal branches, the direct
caller edge and first continuation instruction, backing permissions and
relocations. The check used LLVM 23.1.5 and the format-specific ELF, PE
and Mach-O readers. Its report `integration/cc-acked-rfc-linked-84fe9a9.json`
has SHA-256 `ac19e8d91efc32d3e3188eb10478108b64323540f9858fbcdd2a166b11652ac4`.

| ISA | Image bytes | Image SHA-256 |
| --- | ---: | --- |
| x86-64 | 108 | `167327b260d97540c19d5f219150d868cdadd137de663f3f4cc2b8ca8bee31ae` |
| ARM64 | 148 | `b13d0d66a1f8f5f8d3dd2dec4632e4f144004f2a3fd90930c159391c4002fbcf` |
| RV64GC | 136 | `8d674e1fb555bc9c718efb7d4c6f246c151ca42368fe0967b3136d09e1a60a9e` |

### Sealed Lean replay

The independently sealed candidate-free source archive at
`98c15d2d9cc28dd1367543b75a50442f6a6d9d31` has SHA-256
`6750cf5789dc45be506a14473f876b4a3228831db6e0677910f04eeefe746f0b`.
The replay compiled these sources before loading the candidate at
`9dcf2a01807fc014b170984c8fc5e1487c8c4ced`. It reused the pinned ISA
imports and compact Expected dependencies from the
[historical seal](quic-cc-acked.md#development-replay) and then checked the
declaration provider, definitional statement equality, and transitive
axioms for each registered theorem. Exports from the sealed Expected
oleans matched all seven linked images, entry addresses, instruction
sites, calls and continuations.

A fresh Lean 4.29.1 kernel replay passed for every ISA. The proofs use
`propext`, `Quot.sound` and `Classical.choice`. The remote development
logs are under `quic_cc_acked_rfc/sealed-replay.gwS1ct`.

| ISA | Fresh replay log | SHA-256 |
| --- | --- | --- |
| x86-64 | `fresh-x86_64.log` | `d48c05f2efb6d4bcf0465542779e20b69fa26134a182215f9d5be9859533ed2a` |
| ARM64 | `fresh-arm64.log` | `db403e03c7cda8342cdecfce637140d5b59f0b2bab20e7a4a45ddbba7ff8f67b` |
| RV64GC | `fresh-riscv64.log` | `497cf7c47f5df4c1cec39c1a458d190e8feff9ec02624e895cc8a387408149a0` |

### Focused vectors

The [focused harness](../../tests/runner/cc_acked_linux.c) passed 216
boundary invocations and 30,000 generated cases per target on native Linux
x86-64, native macOS ARM64, and QEMU Linux ARM64 and RV64GC. It covers both
growth modes, recovery, each arithmetic failure, overlapping read-only
inputs, and the entire state and input byte frame. Linux tests used the
exact build's `quic.o`. The native macOS ARM64 harness loaded the same
148 checked instruction bytes into its text section.

| Profile | Focused test log SHA-256 |
| --- | --- |
| Linux x86-64 | `80cde7b8338bdc3a780a4baff3b55900fc8a7c3f431d49ad5030886be02c2986` |
| Linux ARM64 | `eca6c9884a5e9a9dc48c146ce263d92f80cf7d732868d1b7b25e1a22c141b91f` |
| Linux RV64GC | `200e7376e802a79a37ad411449d4a29deebe6a09dd8a33b9dc668d2a6aaa045a` |
| macOS ARM64 | `d61665f1d6cfdbf722f042c4a305969b1051f3a403ff8cc6cdb36526f2bf2add` |

The historical [three-argument baseline](quic-cc-acked.md) remains pinned
to its recorded build. The four-argument registration is development
evidence. Official CI and the final caller linkage have separate checks.
