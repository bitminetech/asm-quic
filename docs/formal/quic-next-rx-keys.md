# Preparing the next receive keys

The [reference](../../lean/Reference/QuicNextRxKeys.lean) selects the server
secret for a client and the client secret for a server. The [memory proof](../../lean/Proofs/QuicNextRxKeysMemory.lean)
tracks a temporary 32-byte secret through [label expansion](quic-expand-label.md)
and [packet key derivation](quic-derive-keys.md). The last two word stores
replace the derived header protection bytes with the current receive key
from connection offset 1640. The [registered contract](../../lean/Expected/QuicNextRxKeysRegistered.lean)
requires termination, the exact 48 bytes, return control, saved registers
and preservation of memory outside the output and stack.

| Expected statement | Proof of `equal` | Code bytes | Stack including calls | Modeled step bound |
| --- | --- | ---: | ---: | ---: |
| [x86-64](../../lean/Expected/QuicNextRxKeysX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicNextRxKeysX86_64Registered.lean) | 125 | 1,712 | 33 + 95,246 + (42 + 3 × 95,246) |
| [ARM64](../../lean/Expected/QuicNextRxKeysARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicNextRxKeysARM64Registered.lean) | 140 | 1,680 | 35 + 48,667 + (41 + 3 × 48,667) |
| [RISC-V](../../lean/Expected/QuicNextRxKeysRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicNextRxKeysRISCV64Registered.lean) | 134 | 1,824 | 50 + 91,280 + (59 + 3 × 91,280) |

## Entry and ownership

The [caller](../reference/tls.md#function-quic_next_rx_keys) supplies a connection
with role, secrets, old header protection key and space for the new keys.
The platform supplies the linked code, seven update label bytes, 22 key
label bytes, mappings and permissions for both children. The proofs establish
the arguments, return addresses and preservation of the saved stack slots.

| ISA | Entry | Execution |
| --- | --- | --- |
| x86-64 | [Canonical addresses, clear direction flag and 1,704 bytes below the return slot](../../lean/Expected/QuicNextRxKeysX86Entry.lean) | [Fetched steps and calls](../../lean/Expected/QuicNextRxKeysX86Outcome.lean) |
| ARM64 | [Aligned stack and readable and writable save area](../../lean/Expected/QuicNextRxKeysARM64Entry.lean) | [Permissions, steps and calls](../../lean/Expected/QuicNextRxKeysARM64Outcome.lean) |
| RISC-V | [Aligned role and key words, stable mappings and ordinary RAM](../../lean/Expected/QuicNextRxKeysRISCV64Entry.lean) | [Retirement and call grants](../../lean/Expected/QuicNextRxKeysRISCV64Outcome.lean) |

The [sample proof](../../lean/Proofs/QuicNextRxKeysRegistered.lean)
constructs buffers, a reader with the actual labels and distinct secret
inputs for each role. It checks validity and
output length. The platform must still supply a loaded machine satisfying
the entry and permission hypotheses.

## Observations

The role, pointers, return address, code, labels and RISC-V mapping are
public. The application secrets, old header protection key, destination
bytes and stack contents may differ. Both runs produce the same modeled
instruction and memory traces through both calls and therefore the same
cost for any price function on traces. The model excludes speculation,
physical leakage and subsequent use of keys. The wrapper has no public
result register. On x86-64, RAX contains the first eight header protection
bytes and must remain private. ARM64 and RISC-V leave the end address
in X0 and a0 respectively.

## Binding and validation

The [checker](../../tests/verification/check_next_rx_keys_linked.py) measures
the wrapper, instruction boundaries, two incoming call windows, update
label and calls to both registered children in each image. Lean proves
the call targets and label addresses under a common slide. The final
compressed RISC-V return at offset 132 fetches four bytes, including two
bytes of measured padding. The loader, LLVM tools and extraction scripts
remain trusted.

The [Lean generator](../../tests/verification/QuicNextRxKeysReferenceVectors.lean)
covers 256 secret pairs including equal pairs, both roles and varying
header protection keys. The [harness](../../tests/verification/quic_next_rx_keys_vectors.c)
checks register contents and all 2,112 arena bytes in 16 layouts per
case for 57,344 comparisons. Linux uses native x86-64 and QEMU for ARM64
and RISC-V. The macOS and Windows checks use linked core slices on Linux
and exclude native loader behavior.
