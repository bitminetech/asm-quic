# `quic_vput2` model boundaries

The three ISA candidates use EthLib's RFC 9000 width-1 encoding. Their
`equal` theorems describe scoped machine calls; official CI must check the
expected statement, complete dependency closure, theorem replay and exact
linked artifact before marking a target verified.

## x86-64

`Quic.Vput2.X86_64.equal` uses x86lean's instruction semantics and the
program-indexed driver. It proves that eight fetched instructions produce the
EthLib bytes, status and return state, and it frames memory outside the two
written bytes. A separate theorem relates public PCs and data addresses to the
actual prefix states. x86lean has no general byte decoder; the modeled
byte-to-constructor mapping and separately pinned LLVM disassembly are a trust
boundary. Its total memory does not establish page mappings or permissions.

## ARM64

`Quic.Vput2.ARM64.equal` uses the pinned Arm64 semantics and decoder. It
establishes seven fetched steps, the exact final state, the EthLib bytes,
access and frame properties, and an architectural observation projection.
Neither the x86-64 nor ARM64 model establishes physical timing, speculative
behavior, runtime loading or the absence of concurrent interference.

## RISC-V 64

`Quic.Vput2.RISCV64Entry.equal` uses Sail fetch, decoding and a fail-closed
site dispatcher to the pinned scalar handlers. It proves seven successful
retirements, reference output, frame and calling guarantees. A separate theorem
reads public PCs and data addresses from successful prefix states.

The dispatcher was manually compared with `LeanRV64D/InstsEnd.lean` at
`sail-riscv-lean@51c635c460125ac87955d061fcd902ce03b8011f`, SHA-256
`7439452a71529a2eccbcec9d0496d01e9fee309785d7893201a0421bc38186f6`.
The upstream full dispatcher selects the listed scalar handlers directly for
ordinary instructions; the compressed handlers expand to the listed base
instructions. The theorem uses the restricted dispatcher, not the full
axiom-bearing dispatcher. The comparison is an audit boundary, not a checked
equivalence theorem.

| Offset | Encoding | Handler |
| --- | --- | --- |
| 0 | `6110` | compressed load expands to `execute_LOAD 0 x10 x12 false 8` |
| 2 | `00865693` | `execute_SHIFTIOP 8 x12 x13 SRLI` |
| 6 | `0406e693` | `execute_ITYPE 64 x13 x13 ORI` |
| 10 | `00d58023` | `execute_STORE 0 x13 x11 1` |
| 14 | `00c580a3` | `execute_STORE 1 x12 x11 1` |
| 18 | `4501` | compressed immediate expands to `execute_ITYPE 0 x0 x10 ADDI` |
| 20 | `8082` | compressed return expands to `execute_JALR 0 x1 x0` |

The scoped entry uses `StableOrdinaryRAM`. The platform must establish stable
translations and permissions, physical separation of output bytes from each
other and the protected footprint, executable fetch coverage, ordinary RAM and
no concurrent interference. The last compressed return fetch may read a
four-byte granule, including two bytes after the modeled image. Virtual
separation alone does not rule out physical aliases. The ISA-to-hardware,
loader, memory and timing relationships remain assumptions.

## Development evidence

The [baseline registration](../formal/quic-vput2.md) records the seven
target-specific baseline types and the replay against the newer runner
manifest. The evidence below concerns the earlier scoped proofs.

The static linked-leaf checker compared the helper image and relocation ranges
in seven linked development runners built from `d30f2da`. The runner manifest
has SHA-256 `097e75342c934f2e24dd7078a3813a623b7f804d9f0d7cc0d002662e364e05cd`.
The candidate image SHA-256 values are
`151663fd13b9dd343df779d25417a263c7d2efb29de9f09597b516e0a96e5142` (x86-64),
`1a487289810debebd308e133d0699a4eaec097a9e13548f8bd859cb3a137765f` (ARM64),
and `09f0ecadf417bc8c743a78f78528f7d2cfcfea1e579505339a756f05fa7ea32a` (RISC-V).
The PE and Mach-O checks use an externally pinned image length; the Mach-O
check relies on pinned LLVM dyld-table decoding. These checks do not establish
runtime mapping, binding, executable permissions, cache visibility, caller
preconditions or complete verification.

All three theorems were replayed in fresh development directories
against separately frozen expected definitions. Their axiom audits reported
only `propext`, `Classical.choice` and `Quot.sound`. The replays reused cached
pinned ISA import oleans and did not use the production isolation wrapper.
The loader, hardware, calling and mapping assumptions remain external, and
these development results do not replace official CI.

The frozen expected source SHA-256 values are
`af16c230372a6278f32ad07584ca305e18b99391126736e0b651f122f3b57a05`
(x86-64), `349ca3a3f889ad73c5cdef6948700473e91f3bc1fff37da3ae909ec3ee45045b`
(ARM64) and `8d01c1b920639f757125ab99e2485a1b0fa44c57808644fc9c14fc998863ff15`
(RISC-V). The ARM64 and RISC-V expected-only olean archives have SHA-256
`6c1198d1748f8a243abbd1f167abeb2cbcb768ee700864bda82dcd4a410dc216` and
`13abeda6d1e0e5ed9d53164c85bf7868f6aef8e752957f5ebf66c9389a246532`, respectively.
The RISC-V imported oleans were reused from the pinned cache; this does not
prove they were freshly compiled from source. Fresh package provenance and
production isolation remain outstanding.
