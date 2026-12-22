# Installing packet keys

The [reference](../../lean/Reference/QuicInstallKeys.lean) selects the peer
secret for receive keys and the local secret for send keys. The
[memory proof](../../lean/Proofs/QuicInstallKeysMemory.lean) preserves the
first 48 bytes through the second derivation and both outputs through the
final flag write. The [registered contract](../../lean/Expected/QuicInstallKeysRegistered.lean)
requires termination and the resulting 96 bytes, flags, return pointer,
saved registers and memory outside the output and stack for every admitted entry.

| Expected statement | Proof of `equal` | Code bytes | Stack including calls | Modeled step bound |
| --- | --- | ---: | ---: | ---: |
| [x86-64](../../lean/Expected/QuicInstallKeysX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicInstallKeysX86_64Registered.lean) | 103 | 1,632 | 30 + 2 × (42 + 3 × 95,246) |
| [ARM64](../../lean/Expected/QuicInstallKeysARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicInstallKeysARM64Registered.lean) | 120 | 1,600 | 30 + 2 × (41 + 3 × 48,667) |
| [RISC-V](../../lean/Expected/QuicInstallKeysRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicInstallKeysRISCV64Registered.lean) | 120 | 1,744 | 48 + 2 × (59 + 3 × 91,280) |

## Entry and ownership

The [caller](../reference/tls.md#function-quic_install_keys) supplies
a space index, role, connection and secret buffers. The platform supplies
the linked instructions, the 22 label bytes, executable mappings and
permissions for both [packet key derivations](quic-derive-keys.md).
Each proof establishes the child arguments and return addresses.

| ISA | Entry | Execution |
| --- | --- | --- |
| x86-64 | [Canonical addresses, clear direction flag and 1,624 bytes below the return slot](../../lean/Expected/QuicInstallKeysX86Entry.lean) | [Fetched steps and calls](../../lean/Expected/QuicInstallKeysX86Outcome.lean) |
| ARM64 | [Aligned stack and readable and writable save area](../../lean/Expected/QuicInstallKeysARM64Entry.lean) | [Permissions, steps and calls](../../lean/Expected/QuicInstallKeysARM64Outcome.lean) |
| RISC-V | [Aligned role and flag words, stable mappings and ordinary RAM](../../lean/Expected/QuicInstallKeysRISCV64Entry.lean) | [Retirement and call grants](../../lean/Expected/QuicInstallKeysRISCV64Outcome.lean) |

The [sample proof](../../lean/Proofs/QuicInstallKeysRegistered.lean)
constructs buffers, a reader with the actual labels and distinct secret
inputs for each role and packet number space. It checks validity and
output length. The platform must still supply a loaded machine satisfying
the entry and permission hypotheses.

## Observations

The role, space index, pointers, return address, code, labels and RISC-V
mapping are public. Both secrets, the initial flags, output bytes and
private stack contents may differ. Paired executions agree on the modeled
instruction and memory traces, including the nested calls. This implies
equal cost for any function of the trace. The model excludes speculative
execution, physical leakage and subsequent use of the keys.

## Binding and validation

The [checker](../../tests/verification/check_install_keys_linked.py)
matches the wrapper, instruction boundaries, two incoming call windows and
both calls to the registered derivation in the same artifact. Lean proves
the derivation and label addresses under a common slide. The loader, LLVM
tools and extraction scripts remain trusted. The final RISC-V return
uses a two-byte fetch within the 120-byte symbol.

The [Lean generator](../../tests/verification/QuicInstallKeysReferenceVectors.lean)
covers 128 secret pairs, including equal pairs, both roles and all three
spaces. The [harness](../../tests/verification/quic_install_keys_vectors.c)
checks the returned pointer and all 2,112 arena bytes in 16 layouts per
case on each of seven targets. Linux uses native x86-64 and QEMU for
ARM64 and RISC-V. The macOS and Windows checks use linked core slices on
Linux and exclude native loader behavior.
