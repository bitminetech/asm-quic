# `quic_wake_at` baseline equality

The [deadline reference](../../lean/Reference/QuicWakeAt.lean) takes the
unsigned minimum. The all-ones word represents an absent deadline.
The [contract](../../lean/Expected/QuicWakeAtContract.lean) requires a
store precisely for a strictly earlier request. Equality and the sentinel
therefore leave the old word untouched. The status is always zero.

The trusted caller supplies separate, aligned words, the current wake as
initialized state, and exclusive access through return. Both deadlines,
addresses and linkage are public. The caller controls invocation timing
and disclosure of the resulting schedule. The environment grants stable
ordinary RAM and executable bytes under the target loader. The RV64 grant
separates writable physical memory from translations, code and input
and permits the wake read before the conditional store. Transport of that
load requires equality of the full RAM image. Only the input and instruction
reads need to remain valid across changes to the wake word.

The [ARM64](../../lean/Proofs/QuicWakeAtARM64.lean),
[x86-64](../../lean/Proofs/QuicWakeAtX86.lean) and
[RV64](../../lean/Proofs/QuicWakeAtRV.lean) proofs follow the fetched
instructions through the return. Their respective upper bounds are seven,
six and six retirements. Only x86-64 consumes callee stack space, eight
bytes for the return address. The trace fixes instruction and data
accesses under an operand-independent cost per retirement and public
access. No call, callback, ownership change or pending effect occurs.

The [artifact check](../../tests/verification/check_transport_leaves.py)
matches the call in `quic_step`, all eight calls in `quic_conn_deadline`
and their continuations. It checks the trailing RV64 halfword required
by the return fetch. The [vectors](../../tests/runner/wake_at_vectors.c)
include high-bit order, equality, absent deadlines and adjacent canaries.
