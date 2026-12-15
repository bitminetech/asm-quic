# Looking up connection and stream handles

[Connection lookup](../reference/node.md#function-quic_conn) and
[stream lookup](../reference/node.md#function-quic_stream) pass pointers to
the state, handle and output word. The [slot reference](../../lean/Reference/QuicSlot.lean)
uses the internal layout from [state.inc](../../include/state.inc). ETHLIB
does not specify these local tables or the handle representation.

| Wrapper | Table and count offsets | Stride | Incoming calls | x86-64 bound | ARM64 bound | RV64 bound |
| --- | --- | --- | --- | --- | --- | --- |
| `quic_conn` | 912 and 920 | 2520 | 2 | 27 | 32 | 34 |
| `quic_stream` | 928 and 936 | 352 | 3 | 27 | 32 | 33 |

Both functions return status zero and write one little-endian word.
The low 32 bits of the handle select the index. A live slot with the
matching generation yields its offset from the state base. Every other
lookup yields zero. An out-of-range index never triggers a slot header read.

## Execution through return

The [entry contract](../../lean/Expected/QuicLookupLayout.lean) requires
an aligned, readable table of the declared size and a stable handle.
The exclusive output, private stack and immutable code have separate
loans. The platform supplies ordinary RAM and executable mappings. RV64
requires coherent address translation, injective writes and protected
translation data. The caller supplies a valid return address outside the
wrapper and callee. No external effects or loans survive return.

Each proof follows the linked setup, stores the stride on the stack and
derives the entry obligations of [the checked slot lookup](quic-slot.md).
It composes the callee's execution with the fetched continuation and
shows that all executions through first return satisfy the
[expected result and observations](../../lean/Expected/QuicLookupBaseline.lean).
The instruction bounds include the nested call. The result is independent
of the old output. The proof preserves the ABI and memory outside the
output and frame. For the same public addresses, table parameters, handle
and consulted header fields, the instruction and data address traces agree.

| Targets | Expected declarations | Proofs |
| --- | --- | --- |
| Linux, Windows and macOS x86-64 | [x86-64](../../lean/Expected/QuicLookupX86_64Targets.lean) | [Equal](../../lean/Proofs/QuicLookupX86_64Equal.lean) |
| Linux, Windows and macOS ARM64 | [ARM64](../../lean/Expected/QuicLookupARM64Targets.lean) | [Equal](../../lean/Proofs/QuicLookupARM64Equal.lean) |
| Linux RV64 | [RV64](../../lean/Expected/QuicLookupRISCV64Targets.lean) | [Equal](../../lean/Proofs/QuicLookupRISCV64Equal.lean) |

Replay checks the [linked images](../../lean/Expected/QuicLookupImages.lean),
incoming instruction windows, call destinations, full slot continuations
and RV64 fetch suffix against the built artifacts. The
[Linux vectors](../../tests/verification/check_lookup_linux.sh) exercise
both wrappers and the child on empty and populated tables, including
generation mismatches, high occupancy bits and boundary indices.
