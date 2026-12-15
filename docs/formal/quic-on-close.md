# Closing a connection on request

[`quic_on_close`](../reference/node.md#function-quic_on_close) implements the
node's application close event. ETHLIB leaves this state machine and its
slot layout to the implementation. The [reference](../../lean/Reference/QuicOnClose.lean)
composes handle resolution with the local closing transition from
[RFC 9000 section 10.2.1](https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1).

## Entry and execution

The caller supplies a stable aligned 32-byte event, exclusive node state,
a bounded connection table and private stack space. The [layout](../../lean/Expected/QuicOnCloseLayout.lean)
and ISA installation records specify the independent extents, lifetimes,
loader mapping, executable code, ordinary memory and concurrency exclusions.
RV64 requires stable, nonaliasing address translation. These are obligations
of the caller and runtime. The proof starts at the handler entry.

The [expected statement](../../lean/Expected/QuicOnCloseBaseline.lean)
covers execution through the first return to `quic_event`. It derives the
arguments to [connection lookup](quic-lookups.md) from the saved event
and node pointers. A missing handle or lifecycle at least three preserves
the entire node. Otherwise the handler marks application close and reuses
the lookup output word for the local reason. It passes the selected slot,
clock, event code and reason to `quic_conn_close`. The proof establishes
the callee entry conditions from the executed prefix, then uses its checked
execution, including the timer and PTO calculation, before restoring the
handler frame. The linked contract checks both destinations and the bytes
at each continuation.

All paths return zero. The result fixes each changed byte and preserves
all other node bytes. No allocation, release, pending operation or OS
interaction occurs. The instruction bounds including callees are 134
on x86-64, 140 on ARM64 and 149 on RV64. The respective stack bounds
including return addresses are 88, 96 and 80 bytes.

## Observations and checks

For the same public addresses, lookup inputs, lifecycle and timer inputs,
including the old reason's zero test, the instruction and data access
traces agree. The application error can affect the specified state stores.
The timing claim covers costs computed from the trace alone.

The [Linux vectors](../../tests/runner/on_close.c) exercise 32,768 calls
per ISA through the [linked test harness](../../tests/verification/check_on_close_linux.sh).
The seven target statements use the matching linked images and checked
callee records, axiom audit and fresh kernel replay.
