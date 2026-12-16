# Discarding a packet number space

The [reference](../../lean/Reference/QuicDiscardSpace.lean) distinguishes
the first discard from a repeated call. Both return zero. Repeating the
operation preserves the entire node. A first discard marks the space,
retires its sent records, releases the send and receive buffers, resets
the CRYPTO cursors, ACK state and PTO backoff, then recomputes the loss
deadline. Each release uses the heap as it stands at that call, since
the first release may coalesce free blocks.

## Entry conditions and guarantees

The [caller](../../lean/Expected/QuicDiscardSpaceInput.lean) lends a node
of independently established extent with a live connection and a valid
heap. It supplies the disjoint 16-byte request and the stack, code and
access permissions for the target. For a first discard it must establish
the ring accounting and separate ownership of the two nonzero CRYPTO
offsets and the sent-record allocation when present.

The [contract](../../lean/Expected/QuicDiscardSpaceModel.lean) requires a
unique first return, ABI preservation, protection of the request and
memory outside the node and private stack, and a checked history for
every execution. The [result](../../lean/Expected/QuicDiscardSpaceOutcome.lean)
preserves ownership of every other allocation. The
[instruction bound](../../lean/Expected/QuicDiscardSpaceCost.lean)
is 5,528 plus 128 times the initial ring count, including nested calls.

The [public inputs](../../lean/Expected/QuicDiscardSpacePublic.lean)
include buffer geometry, the selected connection and space, and whether
the space was already discarded. The first discard also compares heap
topology, release offsets, the retirement control fields and the clock
and nineteen recovery words used by the timer after retirement and
clearing. Equal public inputs give identical instruction and access
histories. This covers timing costs determined by those histories under
the target's value-independent instruction timing assumption.

## Linked code and registered statements

The [link maps](../../lean/Expected/QuicDiscardSpaceImages.lean) bind
the setups, calls and continuations in `quic_handshake_complete`,
`quic_confirm`, `quic_packet_in` and `quic_packet_finish`.
The [artifact checker](../../tests/verification/check_nested_calls.py)
checks `quic_space`, `quic_drop_space_records`, both calls to
`quic_heap_free` and `quic_set_loss_timer` against the checked callees
for the same target and artifact, including RV64 fetch padding.

| ISA | OS | Expected | Proof |
|---|---|---|---|
| ARM64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicDiscardSpaceARM64.lean) | [Theorems](../../lean/Proofs/QuicDiscardSpaceARM64.lean) |
| x86-64 | Linux, macOS, Windows | [Statements](../../lean/Expected/QuicDiscardSpaceX86.lean) | [Theorems](../../lean/Proofs/QuicDiscardSpaceX86.lean) |
| RV64 | Linux | [Statement](../../lean/Expected/QuicDiscardSpaceRISCV64.lean) | [Theorem](../../lean/Proofs/QuicDiscardSpaceRISCV64.lean) |

The [Linux object harness](../../tests/runner/discard-space-linux.sh)
runs [56 cases](../../tests/runner/discard_space_linux.c) across the
three packet number spaces, handshake transitions, allocation combinations
and ring layouts. It compares the entire node and checks repeated discard.
