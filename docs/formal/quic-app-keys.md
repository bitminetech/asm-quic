# Application traffic secrets and 1-RTT keys

The [Lean reference](../../lean/Reference/QuicAppKeys.lean) applies
[secret derivation](quic-derive-secret.md) twice to the master secret
and transcript through the server Finished. The two labels are
`c ap traffic` and `s ap traffic`. The [memory proof](../../lean/Proofs/QuicAppKeysMemory.lean)
preserves the digest and both traffic secrets as [key installation](quic-install-keys.md)
writes the current keys and [receive key preparation](quic-next-rx-keys.md)
derives the next receive key and IV.

## Registered claim

For each platform, [`equal`](../../lean/Expected/QuicAppKeysRegistered.lean)
requires a terminating execution from every admitted entry, exact outputs,
return control, restoration of the stack and saved registers, and equal
modeled observations for two runs with the same public inputs.

| Expected statement | Proof | Code bytes | Wrapper steps | Stack including calls |
| --- | --- | ---: | ---: | ---: |
| [x86-64](../../lean/Expected/QuicAppKeysX86_64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicAppKeysX86_64Registered.lean) | 120 | 30 | 1,808 |
| [ARM64](../../lean/Expected/QuicAppKeysARM64Registered.lean) | [Linux, macOS, Windows](../../lean/Proofs/QuicAppKeysARM64Registered.lean) | 116 | 29 | 1,776 |
| [RISC-V](../../lean/Expected/QuicAppKeysRISCV64Registered.lean) | [Linux](../../lean/Proofs/QuicAppKeysRISCV64Registered.lean) | 120 | 46 | 1,936 |

The execution budget adds two secret derivations at the input transcript
length, one installation and one receive update to the wrapper steps.
The resulting bound is at most 2,400,000 modeled steps for lengths up to
7,440 bytes. The exact budgets appear in the expected statements.

## Entry conditions

The [caller](../reference/tls.md#function-quic_app_keys) supplies a 1,944-byte
connection region and a separate 8,168-byte TLS region. The master secret
starts at TLS offset 184. The transcript length and data start at 720 and
728. The platform supplies the linked images, three label regions and
memory permissions for every child at the computed arguments. The proofs
establish the child arguments, return sites, stack bounds and preservation
of the saved slots.

| ISA | Entry | Execution |
| --- | --- | --- |
| x86-64 | [Canonical addresses, direction flag clear, 1,800 bytes below the return slot](../../lean/Expected/QuicAppKeysX86Entry.lean) | [Fetched steps and calls](../../lean/Expected/QuicAppKeysX86Outcome.lean) |
| ARM64 | [Aligned stack and readable and writable save area](../../lean/Expected/QuicAppKeysARM64Entry.lean) | [Steps, permissions and calls](../../lean/Expected/QuicAppKeysARM64Outcome.lean) |
| RISC-V | [Aligned stack, ordinary RAM and physical separation](../../lean/Expected/QuicAppKeysRISCV64Entry.lean) | [Retirement and call grants](../../lean/Expected/QuicAppKeysRISCV64Outcome.lean) |

The [sample proof](../../lean/Proofs/QuicAppKeysRegistered.lean) constructs
buffers and a reader with the linked label bytes for both roles, every
permitted transcript length and distinct master secrets. A loaded machine
satisfying the platform hypotheses remains an entry assumption.

## Effects and disclosure

The allowed writes outside the stack are the 32-byte TLS digest at offset
616 and the following connection regions.

| Offset | Bytes | Effect |
| ---: | ---: | --- |
| 1336 | 8 | Set the two low flag bits and retain the others |
| 1608 | 96 | Receive and transmit records, each with a key, IV, zero padding and header protection key |
| 1832 | 64 | Client then server application traffic secret |
| 1896 | 48 | Next receive record with the current receive header protection key |

The public inputs include the role, transcript length, pointers, return
site, linked images, labels and RISC-V mapping. The master secret,
transcript bytes, flags and previous output bytes may differ. Both runs
have identical modeled instruction and memory traces, including all nested
calls. Consequently any cost function on those traces gives the same
result. The model excludes speculation, physical leakage and later use of
the data. The wrapper has no public result register. On x86-64, RAX
contains the first eight receive header protection bytes and must remain
private. ARM64 and RISC-V leave the connection end address in X0 and a0.

## Binding and validation

The [checker](../../tests/verification/check_app_keys_linked.py) matches
the linked wrapper, instruction boundaries, two traffic labels and both
incoming call windows. It checks all four calls against child registrations
from the same artifact and source revision. Lean proves the relative target
and label addresses under relocation. The loader, LLVM tools and extraction
scripts remain trusted.

The [Lean vector generator](../../tests/verification/QuicAppKeysReferenceVectors.lean)
uses both roles at 213 transcript lengths, including 0 and 7,440.
The [harness](../../tests/verification/quic_app_keys_vectors.c) checks
the result register and all 10,496 arena bytes at 16 layouts per case.
The 47,712 comparisons cover native Linux x86-64, Linux ARM64 and RISC-V
under QEMU, and linked macOS and Windows core slices executed on Linux.
The slice tests exclude native loader behavior.
