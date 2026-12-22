# Drawing bytes from the node generator

[`quic_random`](../reference/node.md#function-quic_random) emits the prefix
of each successive SHA-256 block required by the [reference](../../lean/Reference/QuicRandom.lean).
It leaves the key unchanged. The [paired loop proof](../../lean/Proofs/QuicRandomLoop.lean)
composes individual draws for any admitted request length. Each pass
increments the little-endian counter modulo 2⁶⁴, preserves the output prefix
and writes exactly the next `min(32, remaining)` bytes. The final counter
advances by `ceil(n / 32)` even if the final block is short.

| Expected statement | Proof | Wrapper bytes | Stack below entry SP | Steps outside the loop | Steps per block |
|---|---|---:|---:|---:|---:|
| [x86-64](../../lean/Expected/QuicRandomX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicRandomX86_64Registered.lean) | 263 | 712 | 19 | ≤ 4,430 |
| [ARM64](../../lean/Expected/QuicRandomARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicRandomARM64Registered.lean) | 264 | 624 | 19 | ≤ 4,876 |
| [RV64](../../lean/Expected/QuicRandomRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicRandomRISCV64Registered.lean) | 218 | 704 | 32 | ≤ 5,843 |

The [packing proof](../../lean/Proofs/QuicRandomMemory.lean) connects the
three header words 64, 24 and 40 and the five payload words to the exact
SHA input. Each ISA proves the preconditions of the imported
[SHA-256 implementation](../models/sha256-dependency.md) and uses its
execution and return proofs. Aligned destinations take the linked
`quic_copy` path. The unaligned path uses inline instructions.
RV64 executes both copies directly in the fetched Sail model, including
the return to the wrapper. The linked fetch windows include two more
bytes after each RV64 function.

The two runs share code placement, node and stack addresses, destination,
length and return address. RV64 also shares the physical mapping. The key,
counter and initial output bytes can differ. The traces agree on instruction
and data access observations, including nested calls and loop counts.
Any cost assigned to those observations agrees. The scope excludes physical
timing, speculation, generator security, secure erasure and caller scheduling.
Volatile registers and private stack bytes may retain secrets.

The environment supplies ordinary memory, permissions, supported instructions
and valid register state under the [x86-64](../../lean/Expected/QuicRandomX86Entry.lean),
[ARM64](../../lean/Expected/QuicRandomARM64Entry.lean) and
[RV64](../../lean/Expected/QuicRandomRISCV64Entry.lean) entry conditions.
The x86-64 caller supplies an additional eight-byte return word.
The [witnesses](../../lean/Expected/QuicRandomRegistered.lean) cover
distinct key and counter inputs, every destination alignment and simultaneous
placement of all three images, stack and data. They leave construction of
a full OS machine and permissions to the environment.

The [binding check](../../tests/verification/check_random_linked.py) checks
all eight incoming windows, the two nested calls, the matching registered
copy implementation and the SHA image including constants. The loader must
preserve the bytes and direct edges under one slide. The
[Lean vectors](../../tests/verification/QuicRandomReferenceVectors.lean)
cross four keys, six counters including wraparound, and 77 lengths from
zero through 257. The harness checks the entire 768-byte arena at each of
eight destination alignments. Linked text runs on Linux, using QEMU for
ARM64 and RV64. Extracted Windows and macOS text exercises the core ABI
without running the native OS loaders.
