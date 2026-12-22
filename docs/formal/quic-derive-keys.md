# QUIC packet key derivation

The [reference](../../lean/Reference/QuicDeriveKeys.lean) assembles a
48-byte PacketKeys value from three expansions of one traffic secret.
The [memory proof](../../lean/Proofs/QuicDeriveKeysMemory.lean) tracks the
completed prefix across each call and the separate four-byte padding store.
The [registered contract](../../lean/Expected/QuicDeriveKeysRegistered.lean)
requires a terminating execution for every admitted state and a shared
trace for each pair with equal public inputs.

| Expected statement | Proof of `equal` | Code bytes | Stack including calls | Modeled step bound |
| --- | --- | ---: | ---: | ---: |
| [x86-64](../../lean/Expected/QuicDeriveKeysX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicDeriveKeysX86_64Registered.lean) | 147 | 1,536 | 42 + 3 × 95,246 |
| [ARM64](../../lean/Expected/QuicDeriveKeysARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicDeriveKeysARM64Registered.lean) | 164 | 1,504 | 41 + 3 × 48,667 |
| [RISC-V](../../lean/Expected/QuicDeriveKeysRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicDeriveKeysRISCV64Registered.lean) | 142 | 1,632 | 59 + 3 × 91,280 |

## Entry and ownership

The caller supplies the [buffers](../reference/packet-protection.md#function-quic_derive_keys)
and meets the core ABI. The platform supplies the linked code, the
22 read-only label bytes, memory permissions and the resources for
[Expand-Label](quic-expand-label.md) under permitted memory changes.
The proofs establish the arguments, register values, label and secret
contents and nested return addresses at each call.

| ISA | Entry | Execution |
| --- | --- | --- |
| x86-64 | [Canonical addresses, clear direction flag and 1,528 bytes below the return slot](../../lean/Expected/QuicDeriveKeysX86Entry.lean) | [Fetched steps and calls](../../lean/Expected/QuicDeriveKeysX86Outcome.lean) |
| ARM64 | [Aligned stack and readable and writable save area](../../lean/Expected/QuicDeriveKeysARM64Entry.lean) | [Permissions, steps and calls](../../lean/Expected/QuicDeriveKeysARM64Outcome.lean) |
| RISC-V | [Aligned padding store, stable mappings and ordinary RAM](../../lean/Expected/QuicDeriveKeysRISCV64Entry.lean) | [Retirement and call grants](../../lean/Expected/QuicDeriveKeysRISCV64Outcome.lean) |

The [sample proof](../../lean/Proofs/QuicDeriveKeysRegistered.lean)
constructs disjoint buffers and a reader with the linked label bytes for
each profile. It exhibits distinct 32-byte secret inputs and the reference
output length. Construction of a loaded machine and its permissions remains
a platform obligation.

## Observations

The code, labels, buffer pointers, stack pointer, return address and
RISC-V address mapping are public. The secret and the contents of the
private stack and output may differ. The paired executions agree on
modeled instruction and memory observations through all three calls
and return the same public end pointer. Any timing function of that trace
agrees. The claim excludes physical leakage, speculation and the caller's
use of results.

## Binding and validation

The [checker](../../tests/verification/check_derive_keys_linked.py) checks
six incoming call windows and the label pool in each runner. It matches
the three outgoing calls to the Expand-Label registration for the same
source and artifact. The RISC-V fetch image includes two trailing bytes.
Lean proves the expansion and pool addresses under a common slide.
The claim relies on loader preservation, LLVM tools and the artifact
extraction and registration scripts.

The [Lean generator](../../tests/verification/QuicDeriveKeysReferenceVectors.lean)
covers 256 constant secrets, 256 mixed secrets and each individual input bit.
The [harness](../../tests/verification/quic_derive_keys_vectors.c) checks the
end pointer and all 192 arena bytes in 32 layouts per secret on each of
seven targets. Linux uses native x86-64 and QEMU for ARM64 and RISC-V.
The macOS and Windows checks execute portable linked core slices on Linux
and exclude native loader behavior.
