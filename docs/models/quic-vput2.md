# `quic_vput2` model boundaries

The x86-64 and ARM64 candidates use EthLib's RFC 9000 width-1 encoding. Their
`equal` theorems describe scoped machine calls; official CI must check the
expected statement, complete dependency closure, theorem replay and exact
linked artifact before marking a target verified. The RISC-V instruction image
and restricted Sail dispatcher have candidate definitions and decode lemmas;
its `equal` proof is not yet complete.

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

The candidate uses Sail fetch, decoding and a fail-closed dispatcher to the
pinned scalar handlers. Correspondence of the restricted dispatcher with Sail's
full dispatch requires an independent audit. The intended entry profile uses
`StableOrdinaryRAM` and requires stable translations and permissions, physical
separation of output from protected memory, executable fetch coverage and no
concurrent interference. Its model and decoder lemmas are not a completed
`equal` theorem.

## Development evidence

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

The x86-64 and ARM64 theorems were replayed in fresh development directories
against separately frozen expected definitions. Their axiom audits reported
only `propext`, `Classical.choice` and `Quot.sound`. The replays reused cached
pinned ISA import oleans and did not use the production isolation wrapper.
The loader, hardware, calling and mapping assumptions remain external, and
these development results do not replace official CI.
