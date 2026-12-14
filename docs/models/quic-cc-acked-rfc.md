# RFC 9002 ACK growth suppression

The four-argument `quic_cc_acked` reads an aligned, public
`window_underused` word. A nonzero value returns success with the whole
state preserved. Zero applies the recovery threshold, slow start, and
integer-byte congestion-avoidance rules in the original NewReno transition.
The ACK caller must capture its application-data or flow-control evidence
before changing bytes in flight and pass the resulting word to every
invocation in the batch. [RFC 9002 §7.8](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.8)
and [Appendix B.5](https://www.rfc-editor.org/rfc/rfc9002.html#name-on-packets-acknowledged)

The [CI registration](../formal/ci-verification.md) checks the current runner's linked address, the relative call from `quic_on_ack`, the continuation and all instruction boundaries. The [RV64 dispatcher check](../../lean/Models/RISCV64Dispatch.lean) reduces the pinned Sail dispatcher at each of the four guard instructions and 30 body instructions. Lean checks definitional equality to the imported application before selecting the ordinary-RAM versions of the memory and control-transfer handlers. The remaining handlers retain their imported definitions. The kernel checks the two resulting site agreement theorems during fresh replay. The addresses and seals below identify earlier development builds.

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
user mappings. Its protected physical footprint keeps code and translation
structures stable and excludes the eight writable window bytes. Each load
uses its own physical backing and compares that word with the entry snapshot.
The window load and store use the same physical address. The loader
supplies immutable executable bytes under the registered slide and alignment. The premises cover the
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

### Historical sealed Lean replay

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

### Rechecked RV64 RAM grants

Both RV64 expected-statement closures were independently sealed at
`0e2819c2b9b5a9c1ec00847a705c8d921011650f`. The archive
`trusted/cc-acked-rfc-ram-0e2819c/source.tar` has SHA-256
`442709dbff538ac4d89ed6cdfa383b490235fbb81a52026669f5b3473f1c13c5`.
The archive includes the original body and RFC gate requirements and both
linked Linux Expected modules. The candidate was
`e9fcb966d75d90c8d2631138b2841833843702c1`.

The [body requirements](../../lean/Requirements/QuicCCAckedRISCV64.lean)
and [gate requirements](../../lean/Requirements/QuicCCAckedRFCRISCV64.lean)
supply entry-anchored fetch, load and store grants. The body preserves each
load's physical word up to that load. The return instructions fetch after a
committed window store. The checked
[`quic_cc_acked.mutates_window`](../../lean/Proofs/QuicCCAckedRISCV64.lean)
lemma shows that a committed update with a differing byte returns normally
with that physical byte changed.

The isolated Lean 4.29.1 replay checked the fetched body and gate
`equal` statements and both linked `linux_equal` statements using the
pinned `CheckScoped` checker. Each linked proof passed fresh kernel replay.
The transitive axiom set consists of `propext`, `Quot.sound` and
`Classical.choice`. The replay log `quic_cc_acked_rfc/ram-replay.YDkGV2/verified.log`
has SHA-256 `7b1b978631a00f896f463eae8ab71787806b374f45917489acd12bbdc7e092e4`.
The sealed model matched the RV64
`84fe9a9` ELF image, including the original body's byte-identical suffix,
and the registered instruction sites, call and continuation. The original
body also matched the historical `f3862f3` ELF, including its
decoded branches and registered incoming edge and continuation. Both
comparisons checked executable backing and relocations.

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

The RAM-grant recheck reran the focused harness and integrated runner on
Linux x86-64, Linux ARM64 and Linux RV64GC at `84fe9a9`. It also reran
the original RV64 focused harness and integrated runner at `f3862f3`.
The focused original RV64 harness passed 18 boundary cases with distinct
and aliased inputs and 30,000 generated cases. The following logs are
stored under `quic_cc_acked_rfc/`.

| Profile | Recheck log | SHA-256 |
| --- | --- | --- |
| Linux x86-64 | `ram-x86_64-vectors.log` | `451f4dbc59e583633704e6e69344806fc80a75327976b59f074c74f27458d136` |
| Linux ARM64 | `ram-arm64-vectors.log` | `758d978f9e4a3cc953acd03499333ea82caa120892053472417d7556264dcae0` |
| Linux RV64GC | `ram-riscv64-vectors.log` | `79349531e1b4c0dcb69164c30b10ce8d4c910981c15cf0660dce9300347c3877` |
| Original Linux RV64GC | `ram-riscv64-original-vectors-recheck.log` | `6dda6fca1389c0e8e7bba9be71f3628dfa7d48dcc3f8ecb30330ca5f0d87016b` |
