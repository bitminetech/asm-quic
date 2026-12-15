# Selecting a connection deadline

[`quic_conn_deadline`](../reference/node.md#function-quic_conn_deadline)
updates one wake word. The [local reference](../../lean/Reference/QuicConnDeadline.lean)
uses the scheduler policy in the node contract and the timer layout in
[state.inc](../../include/state.inc). ETHLIB leaves these internal scheduler
decisions to the transport implementation.

A finished connection contributes only the node clock. Other connections
contribute loss, idle, closing, ping, previous-key expiry and the application
ACK deadline, in that order. Until handshake completion they also contribute
the start time plus 1,000 times the handshake timeout in milliseconds. The
calculation keeps the low 64 bits. Folding unsigned minimum over the prior
wake word and these candidates preserves any earlier wake time.

## Execution and memory

The [entry contract](../../lean/Expected/QuicConnDeadlineLayout.lean) supplies
stable, aligned connection and node inputs and an exclusive wake word.
The stack, wake word and executable code are separated from the input data.
On RV64 the platform supplies ordinary mapped RAM and stable translation
with distinct physical writes. The handshake candidate occupies a private
stack word. Only the wake word and the declared frame can change.

The [expected statement](../../lean/Expected/QuicConnDeadlineBaseline.lean)
covers every execution through the first return to `quic_connections`.
Each path executes one, six or seven calls. All eight possible call sites
use the checked `quic_wake_at` theorem. The proof derives the callee inputs,
continuations and memory permissions from the executed instructions and
tracks the previous minimum across calls. It restores the saved registers
and stack, returns zero and bounds execution including callees by 128
instructions. Equal public addresses, prior wake and eligible timer lists
determine the complete control and memory address trace.

| ISA | Targets | Stack including calls |
|---|---|---|
| [x86-64](../../lean/Proofs/QuicConnDeadlineX86_64Equal.lean) | Linux, Windows, macOS | 56 bytes |
| [ARM64](../../lean/Proofs/QuicConnDeadlineARM64Equal.lean) | Linux, Windows, macOS | 64 bytes |
| [RV64](../../lean/Proofs/QuicConnDeadlineRISCV64Equal.lean) | Linux | 48 bytes |

The [linked placements](../../lean/Expected/QuicConnDeadlineImages.lean)
include the eight instructions preceding the incoming call, the incoming call and
its continuation, and every internal call and continuation.
The [Linux runner](../../tests/verification/check_conn_deadline_linux.sh)
checks 32,768 cases per ISA against an independent calculation.
