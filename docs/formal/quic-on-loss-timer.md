# quic_on_loss_timer

The [caller](../reference/recovery.md#function-quic_on_loss_timer) supplies
a writable node arena and a separate read-only word containing the offset
of the connection. The caller keeps the arena exclusively owned, the
executable images and address mappings stable, and the entire nested
stack available. The [entry predicate](../../lean/Expected/QuicOnLossTimerOutcome.lean)
relates the selected packet space to the state. Loss processing requires
the detector's ring, ownership and retirement resources. Initial and
Handshake probes require a valid sent ring for the rewind.

## Expiration

The [reference](../../lean/Reference/QuicOnLossTimer.lean) follows
[RFC 9002 Appendix A.9](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.9).
Ties select the first space in Initial, Handshake, Application order.
On the loss path, detection produces an intermediate arena. Ring trimming
reads the remaining live bits there. On the probe path the handler marks
the selected probe, rewinds outstanding CRYPTO data when appropriate and
increments the timeout count with saturation at the largest unsigned
64-bit value. Both paths rearm from the updated state and return zero.
The [postcondition](../../lean/Expected/QuicOnLossTimerMachine.lean)
preserves the request and every address outside the arena and scratch.

## Execution and disclosure

The [linked map](../../lean/Expected/QuicOnLossTimerLinked.lean) binds the
setup and return into `quic_conn_timers` and ten outgoing sites. The
[execution relation](../../lean/Expected/QuicOnLossTimerExecution.lean)
stops at the first return. A separate path certificate supplies the
instruction access checks, the grants at each actual child entry and
the child's trace. The [bound](../../lean/Expected/QuicOnLossTimerBudget.lean)
charges loss processing for the detector plus 704 instructions and 13
per occupied record. Probe processing allows 1280 instructions plus
the rewind bound for the sent ring.

The [public relation](../../lean/Expected/QuicOnLossTimerPublic.lean)
includes addresses, recovery inputs, Handshake flags, the backoff count,
the branch and selected space. The loss path also uses the detector's
public relation, ring geometry and live bits. A non-Application probe
compares the public trace inputs of the rewind child. Both paths compare the
public words supplied to timer selection. Equal public inputs give equal
nested instruction and access traces and therefore equal costs for every
charge on that trace.

The proofs cover [ARM64](../../lean/Proofs/QuicOnLossTimerARM64Equal.lean),
[x86-64](../../lean/Proofs/QuicOnLossTimerX86Equal.lean) and
[RV64GC](../../lean/Proofs/QuicOnLossTimerRISCV64Equal.lean).
