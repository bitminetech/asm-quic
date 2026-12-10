# `quic_ring_free` development evidence

The [registered Section 8 baseline](../formal/quic-ring-free.md) adds
profile-specific linked and runtime conditions to the scoped development
evidence recorded here.

## Source

The [Lean reference](../../lean/Reference/QuicRingFree.lean) implements the
unsigned ring capacity rule specified in the [recovery requirements](../reference/recovery.md#function-quic_ring_free).
`Quic.RingFree.available_spec` establishes the reference predicate.
The repository defines this storage rule within the loss recovery described by RFC 9002.

The leaf models use the same instructions across their supported OS builds.

- [ARM64](../../lean/Models/QuicRingFreeARM64.lean) uses the Arm64 Lean semantics at `b0f729accbc21a0413e7ca4e1da43fa45b5f2e1b`.
- [x86-64](../../lean/Models/QuicRingFreeX86_64.lean) uses X86Lean at `2a32a6ec0b5ddfe625f3720ac647082830390917`.
- [RISC-V](../../lean/Models/QuicRingFreeRISCV64.lean) uses the RV64GC Sail import at `51c635c460125ac87955d061fcd902ce03b8011f` and Lean Sail at `079463134b9c50450b8393e1566a09fc492a34d9`.

Each `equal` theorem combines a seven-instruction fetched
replay with status 0, the reference output, the memory and ABI register frame,
and a trace of executed sites and data addresses. The trace depends on the
public code and buffer addresses and, on x86-64, the public stack address
used by `ret`. Count and capacity values affect only the declared Boolean
result. The timing scope is the architectural trace and instruction count.

## Assumptions

The calling environment supplies the executable image and a running ISA
state, a valid ABI return path, and the covered aligned and accessible
argument extents. It owns the buffers for the duration of the call, protects
the input against concurrent mutation, and supplies a writable output
separated from input, code, and any stack return slot. ARM64 and RISC-V
return through the link register. x86-64 reads a canonical return target from
the caller stack and advances the stack pointer by eight bytes.

The RISC-V contract assumes stable Linux user mappings in ordinary RAM,
without device semantics or page-table bookkeeping during the call. The
platform establishes a physical footprint for code, input and translation
structures that excludes the output, including across virtual aliases. Sail
may fetch a four-byte granule for the final compressed return. When it does,
the two trailing bytes must be fetchable and can have arbitrary values.
The model uses Sail's fetch and decoders and invokes the seven restricted
instruction handlers, including the expanded handlers for the three
compressed encodings. Full-dispatch correspondence remains a separate
boundary.

## Development replay

The candidate proofs were replayed using Lean 4.29.1 with frozen expected
definitions and pinned ISA imports. Each audit found only `propext`,
`Classical.choice`, and `Quot.sound` or a subset of those axioms.

| ISA | Candidate theorem | Expected-only olean archive SHA-256 |
| --- | --- | --- |
| ARM64 | `Quic.RingFree.ARM64.equal` | `8308a7f39cae0fec580e21ec824e7b313b3dceeb4816d9b7ef22a9d230d64d6c` |
| x86-64 | `Quic.RingFree.X86_64.equal` | `a0a0fd7d3a023fdc70829df2f4a4ef5e482eddc7fd986b53663bee316a241f6a` |
| RISC-V | `Quic.RingFree.RISCV64.equal` | `ea56d223349eb7362191ff2d13143510bfe1c7b76a5e57fd9eb4293e8db3606b` |

## Built images

Seven boundary vectors, including equal, over-capacity and unsigned high-bit
cases, passed in the Lean reference and Linux helper from
`0539cb48e0267a73e81fc5f12db619e280edf036`. x86-64 ran natively.
ARM64 and RISC-V ran under QEMU.

The model bytes match the independently extracted Linux symbol images
byte for byte. The pinned development linked-leaf checker compared these
images with the seven linked runners from that commit and found matching
symbols and acceptable relocation ranges. The artifact manifest SHA-256 is
`08ccc451ab60a236ed5ecd57c8f9011652330b66d60e61bf65ebc113f6e8c816`.
The seven-check log SHA-256 is
`7b5071c777cf0ad7dcbcef9dc9adab4fa3185bbe185edd478be5870db559db23`.

| ISA | Linked runner profiles checked | Bytes | Image SHA-256 |
| --- | --- | ---: | --- |
| x86-64 | Linux, macOS, Windows | 26 | `6fb1e16b0d8c20978d17fbfa17d88e132434168117f1592f0ded1ca0aa07bea9` |
| ARM64 | Linux, macOS, Windows | 28 | `6e5c3527ad5c302a05fb18205ecd873769f00329cc8bd4a02195b85d0ca097ee` |
| RISC-V | Linux | 22 | `2c95801a2e7026894d78ddb7ef3a19dee9e0e5fd96c2a55388dea678deb67b53` |

The development checker uses object-format symbol and relocation data. The
Mach-O check also uses the externally supplied image length and pinned LLVM
dyld-table decoding. Section 8 checked status remains open pending official
CI statement, kernel and artifact validation, runtime loader and binding
evidence, and checked caller and dispatch paths. The proofs cover the leaf
under its declared calling contract.
