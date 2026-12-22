# QUIC key update

[`quic_key_update`](../reference/tls.md#function-quic_key_update) rotates the
receive slots, advances both application secrets and prepares new traffic
keys. The [Lean reference](../../lean/Reference/QuicKeyUpdate.lean) defines
the result from the original bytes. The [postcondition](../../lean/Expected/QuicKeyUpdateMemory.lean)
compares all of the following fields and preserves every byte outside the
writable ranges and the private stack.

| Connection offset | Bytes | Value on return |
| ---: | ---: | --- |
| 1608 | 48 | Incoming next receive keys |
| 1656 | 48 | New transmit key, IV, padding and retained transmit header protection key |
| 1832 | 32 | Updated client secret |
| 1864 | 32 | Updated server secret |
| 1896 | 48 | Future receive keys with the promoted receive header protection key |
| 1944 | 48 | Incoming current receive keys |
| 1992 | 8 | Phase bit XOR 1 |
| 2000 | 8 | All ones in the receive phase packet number |
| 2016 | 8 | Zero |

The local first packet number at offset 2,024 is separate. The caller uses
`quic_phase_start` to write that number and the previous-key deadline.

## Registered execution

The [requirements](../../lean/Expected/QuicKeyUpdateRegistered.lean) cover
termination, state, ABI preservation, stack bounds and matching observations.
The wrapper calls [copy](quic-copy.md) four times, [label expansion](quic-expand-label.md)
twice, [key derivation](quic-derive-keys.md) once and
[next receive keys](quic-next-rx-keys.md) once. The expansion and its
copy back to the connection share a loop. The six static call sites
therefore account for eight invocations.

| Target proofs | Function bytes | Stack with callees | Steps including copies, before cryptographic callees |
| --- | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicKeyUpdateX86_64Registered.lean) | 444 | 1,856 | ≤ 305 |
| [ARM64](../../lean/Proofs/QuicKeyUpdateARM64Registered.lean) | 504 | 1,824 | 260 |
| [RISC-V](../../lean/Proofs/QuicKeyUpdateRISCV64Registered.lean) | 426 | 1,984 | ≤ 310 |

The RISC-V fetch image includes two additional bytes for the final fetch.
The overall budget includes the bounds for both expansions and both key
routines and stays below 860,000 modeled steps.

## Entry conditions and observations

The external caller controls preparation, invocation timing and the use of
results. It must keep these independent of secrets except for the specified
protocol use of the new keys. It provides at least 2,024 bytes of connection storage aligned to
eight bytes. The role and phase are bits. The platform supplies the
linked instructions, the seven bytes of `quic ku`, the key derivation
label pool, the private stack and child access permissions. The
[x86-64 entry](../../lean/Expected/QuicKeyUpdateX86Entry.lean) requires
canonical addresses and forward string operations. The
[ARM64 entry](../../lean/Expected/QuicKeyUpdateARM64Entry.lean) specifies
instruction and data access conditions. The
[RISC-V entry](../../lean/Expected/QuicKeyUpdateRISCV64Entry.lean) and
[child grants](../../lean/Expected/QuicKeyUpdateRISCV64Outcome.lean)
require ordinary RAM, stable mapping, disjoint physical writes and
the modeled instruction extensions. The caller owns the connection and
stack throughout the synchronous invocation. The routine makes no callbacks
or OS calls. The caller must commit the new state before exposing results.

The [sample proof](../../lean/Proofs/QuicKeyUpdateRegistered.lean) supplies
consistent buffers, constants and distinct client secrets for each role
and phase. These witnesses cover the input and address geometry. A loader
must still establish the full machine and permission assumptions.

Two runs sharing the public role, stack, connection and return addresses
and the same code placement have the same modeled control and memory
access trace. On RISC-V the physical mapping is shared too. This yields
equal cost for any function of that trace. The claim excludes physical
timing effects outside the instruction models. The x86-64 scratch result
in RAX contains the low eight bytes of the promoted receive header
protection key and must remain private. ARM64 and RISC-V leave the
connection address plus 1,944 in the result register.

## Linked code and vectors

The [checker](../../tests/verification/check_key_update_linked.py)
compares the image, instruction boundaries, label, nested calls and
their continuations against the same runner as the child proofs.
It checks incoming calls from `quic_packet_in` and `quic_maybe_key_update`.

The [vector generator](../../tests/verification/QuicKeyUpdateReferenceVectors.lean)
covers both roles and both phases. The [harness](../../tests/verification/quic_key_update_vectors.c)
checks the scratch result and all 2,208 bytes of its arena for 1,024 inputs
at 16 aligned placements per target. The [linked vector driver](../../tests/verification/check_key_update_linked_vectors.py)
runs the target code on Linux, using native x86-64 and QEMU for ARM64
and RISC-V. The macOS and Windows cases exercise extracted code and data
under the core ABI. Native loader behavior remains a platform assumption.
