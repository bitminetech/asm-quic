# Completing the TLS handshake

The [reference](../../lean/Reference/QuicHandshakeComplete.lean) implements
the transition in [RFC 9001 §4.1](https://www.rfc-editor.org/rfc/rfc9001#section-4.1).
Both roles set the TLS stage to done, activate the connection and schedule
CONNECTED. A server also confirms the handshake, schedules HANDSHAKE_DONE
and discards the Handshake space. A client waits for confirmation.

## Memory and ownership

The [caller](../reference/tls.md#function-quic_handshake_complete) supplies
a live connection, an aligned eight-byte request, a valid node heap and a
separate TLS allocation. The [input requirements](../../lean/Expected/QuicHandshakeCompleteInput.lean)
include the ring and recovery invariants for a first server discard.
The wrapper constructs the two-word request in its frame. The proof reads
both words from the actual child memory and establishes the discard
preconditions before handing over the node.

The [contract](../../lean/Expected/QuicHandshakeCompleteModel.lean)
requires a unique first return with status zero, a preserved request,
the target ABI, and a frame protecting memory outside the node and private
stack. Both roles retain the TLS allocation and its offset. The client
keeps all allocations. Only a first server discard can release the two
Handshake CRYPTO buffers.

## Execution and disclosure

The client executes at most 40 instructions. The server executes at most
5,572 plus 128 times the initial Handshake ring count, including nested
calls. The public inputs are buffer geometry, the connection and TLS
offsets and the role. For a server they also include the prior discard
decision and, on first discard, the allocator topology, release offsets,
retirement key and recovery fields used by the timer. The comparison
covers the instruction and data access histories, including the child,
and all costs determined by those histories. It assumes value-independent
instruction timing.

## Linked code and registered statements

The [artifact checker](../../tests/verification/check_nested_calls.py)
compares the [link maps](../../lean/Expected/QuicHandshakeCompleteImages.lean)
with the eight setup instructions, call and continuation in each of
`quic_client_finish` and `quic_tls_message`. It binds the child call to the
checked [space discard](quic-discard-space.md) in the same image, including
the distinct RV64 fetch padding of each function.

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicHandshakeCompleteARM64.lean) | [Theorems](../../lean/Proofs/QuicHandshakeCompleteARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicHandshakeCompleteX86.lean) | [Theorems](../../lean/Proofs/QuicHandshakeCompleteX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicHandshakeCompleteRISCV64.lean) | [Theorem](../../lean/Proofs/QuicHandshakeCompleteRISCV64.lean) |

The [Linux harness](../../tests/runner/discard-space-linux.sh) exercises
both roles and checks the entire node against the expected state.
