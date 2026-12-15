# Packet number space retirement

[The caller contract](../reference/recovery.md#function-quic_drop_space_records)
describes the initialized state, request, ownership and disclosure assumptions.
[The reference](../../lean/Reference/QuicDropSpaceRecords.lean) uses ETHLIB
little-endian conversions and the local packet space and ring layouts. The
caller supplies consistent in-flight and outstanding counters. The function
retires records without reporting a loss or acknowledgement to congestion
control or frame handlers.

## Proof

The [common statement](../../lean/Expected/QuicDropSpaceRecordsBaseline.lean)
relates the first machine return to the reference status and every byte of
the state extent. It requires the ABI and memory frame, an execution trace
and a bound of `128 + 128 * count` trace events. The caller lends exclusive
state and writable stack storage. Code, request and live storage must be
separate. The stack bounds include the nested call and return slots.

The [loop invariant](../../lean/Proofs/QuicDropSpaceRecordsProgress.lean)
tracks the prefix already visited, the sum of debits and the unchanged
geometry of the original ring. Each lookup uses a valid occupied index.
Retirement clears only the selected live bits and subtracts only the
in-flight sizes. The space lookup locates the outstanding counter to reset.
An empty ring skips the trim. Otherwise the trim reads the updated live bits
and writes the new head and count. The public trace includes all three
callee paths, including wraparound. Its inputs include record liveness,
space, size, flight flag and flight accounting. This trace property concerns
the modeled control and memory accesses.

## Linked execution

The [linked images](../../lean/Models/QuicDropSpaceRecordsLinked.lean)
include setup, calls and continuations from discard and Retry. Registration
checks the instruction boundaries and bytes against the runner, the nested
direct destinations and each callee's own recorded incoming edge. RV64
includes fetch padding in protected executable ranges. Its platform premises
supply ordinary RAM, address translation and instruction fetch grants.
The proof derives argument values, child entry conditions, return paths and
the effect of stores.

The [x86-64](../../lean/Proofs/QuicDropSpaceRecordsX86Equal.lean),
[ARM64](../../lean/Proofs/QuicDropSpaceRecordsARM64Equal.lean) and
[RV64GC](../../lean/Proofs/QuicDropSpaceRecordsRISCV64Equal.lean) proofs
instantiate the common simulation. The [Lean vectors](../../tests/verification/QuicDropSpaceRecordsVectors.lean)
and [Linux image vectors](../../tests/runner/drop_space_records_image_vectors.c)
exercise the retirement and trimming cases separately from kernel replay.
