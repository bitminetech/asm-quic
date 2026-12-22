# QUIC key update decision

[`quic_maybe_key_update`](../reference/tls.md#function-quic_maybe_key_update)
reads the gate and the clock from the incoming connection and state.
The [reference](../../lean/Reference/QuicMaybeKeyUpdate.lean) uses unsigned
comparisons throughout. It requires state 2, flag bit 3, the all-ones
previous-key deadline, enough sent packets, a largest acknowledgment
other than all ones and a first packet number at most that acknowledgment.
A zero threshold selects the default of 1,000,000.

## Memory and execution

On a failed check the [postcondition](../../lean/Expected/QuicMaybeKeyUpdateMemory.lean)
preserves every byte outside the private stack. A successful call applies
[the key rotation](quic-key-update.md) first. The receive phase packet
number at offset 2,000 becomes all ones. [Phase start](quic-phase-start.md)
writes the first local packet number at 2,024 from the next application
packet number at 1,344. It writes the previous-key deadline at 2,008
using the clock at state offset 208 and the uncapped PTO. The deadline
saturates at `2^64 - 2`. The state and all other bytes outside the specified
writes and stack remain unchanged.

| Proof | Function bytes | Stack including callees | Maximum wrapper steps on update | Phase start including PTO |
| --- | ---: | ---: | ---: | ---: |
| [x86-64](../../lean/Proofs/QuicMaybeKeyUpdateX86_64Registered.lean) | 104 | 1,872 | 24 | 59 |
| [ARM64](../../lean/Proofs/QuicMaybeKeyUpdateARM64Registered.lean) | 172 | 1,920 | 43 | 59 |
| [RISC-V](../../lean/Proofs/QuicMaybeKeyUpdateRISCV64Registered.lean) | 146 | 2,096 | 53 | 66 |

The RISC-V final fetch covers two more bytes. The
[registered bounds](../../lean/Expected/QuicMaybeKeyUpdateRegistered.lean)
include the key rotation budget as well. On the active path the result
register holds zero from phase start. Callers ignore the result register
on early exits.

## Assumptions and observations

The caller owns the connection, state and stack for the entire call.
It supplies aligned, separate storage, an initialized connection and valid
role and phase bits. The loader and platform must provide stable code,
constants and permissions for the wrapper and its children. The
[x86-64 resources](../../lean/Expected/QuicMaybeKeyUpdateX86Resources.lean)
include canonical addresses and the entry requires a clear direction flag.
[ARM64 grants](../../lean/Expected/QuicMaybeKeyUpdateARM64Resources.lean)
describe accessible cells across the saves and restores.
[RISC-V grants](../../lean/Expected/QuicMaybeKeyUpdateRISCV64Resources.lean)
require the established translation and ordinary RAM conditions.
The [sample proofs](../../lean/Proofs/QuicMaybeKeyUpdateRegistered.lean)
exhibit address layouts, both decisions and distinct client secrets
with equal gate and clock inputs. Full machine initialization remains a
platform obligation.

The public inputs include the stack, connection, state and return addresses,
code placement, role, gate, clock and PTO data, and RISC-V mapping.
Two runs sharing them execute the same modeled instruction and memory
access trace, including both callees when triggered. Any cost computed
from this trace is equal. Physical timing beyond the ISA models is outside
the claim. The caller keeps secret data, temporary registers and private
stack storage confidential and controls when the new state becomes visible.

## Linked code and test cases

The [placement checker](../../tests/verification/check_maybe_key_update_linked.py)
compares the incoming call from `quic_conn_timers`, the wrapper image,
both nested calls and continuations against the linked runner. It checks
the child registrations and the phase timer's PTO dependency.

The [generator](../../tests/verification/QuicMaybeKeyUpdateReferenceVectors.lean)
crosses 20 gate cases with 16 data sets and both role and phase bits.
The [harness](../../tests/verification/quic_maybe_key_update_vectors.c)
compares all 3,072 bytes of its arena at 16 placements per case. The
[linked driver](../../tests/verification/check_maybe_key_update_linked_vectors.py)
runs all seven targets on Linux with native x86-64 or QEMU for ARM64 and
RISC-V. The Windows and macOS cases exercise extracted core code and
data. Native loaders remain outside these tests.
