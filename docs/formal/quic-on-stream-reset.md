# Handling a stream reset event

[`quic_on_stream_reset`](../reference/streams.md#function-quic_on_stream_reset)
accepts a validated event and an exclusive state arena. The
[reference](../../lean/Reference/QuicOnStreamReset.lean) uses the
[slot lookup](quic-lookups.md) and [local reset](quic-stream-reset-local.md)
references. The event, generation-tagged handle and allocation layout
are specific to this transport and are outside ETHLIB's wire format model.

A stale handle or out-of-range index leaves the entire arena unchanged.
For a live handle the handler passes a pointer to the resolved offset and
a pointer to the event's application error code. The first reset releases
the queued fragments. A repeated reset updates the error code without
releasing those fragments again. The [ownership proof](../../lean/Proofs/QuicOnStreamResetTransport.lean)
accounts for each allocation through the call and preserves unrelated
allocations. Both paths return zero and perform no OS actions.

## Execution boundary

The caller supplies the [entry conditions](../../lean/Expected/QuicOnStreamResetLayout.lean)
including aligned, independently accessible input and state, a stable
stream table and disjoint stack and code loans. The selected live slot must
own disjoint, finite send and receive chains in a well-formed heap.
The loader supplies the linked images and permissions. RV64 also requires
stable translation, ordinary memory and nonaliasing writes. The two
callees reuse stack space below the handler's private frame.

The [expected statement](../../lean/Expected/QuicOnStreamResetBaseline.lean)
follows the dispatcher call through its first return. The handler proves
the lookup arguments and the conditional reset arguments from retired
instructions. The linked checks cover the incoming setup, the two calls
and their continuations, with checked callees on the same target.
Instruction bounds include lookup and slot selection. Add at most 128
instructions plus 2,424 per queued fragment for a live reset.

| ISA | Targets | Handler and lookup instruction bound | Handler frame in bytes |
| --- | --- | ---: | ---: |
| [ARM64](../../lean/Proofs/QuicOnStreamResetARM64Equal.lean) | Linux, macOS, Windows | 50 | 48 |
| [x86-64](../../lean/Proofs/QuicOnStreamResetX86_64Equal.lean) | Linux, macOS, Windows | 46 | 32 |
| [RV64](../../lean/Proofs/QuicOnStreamResetRISCV64Equal.lean) | Linux | 52 | 32 |

Public inputs comprise the code and buffer layout, lookup inputs and
selected header fields, queue offsets, heap topology and reset and
receive-complete bits. Equal public inputs produce the same instruction
and data access traces. The error code and fragment contents remain
private under this observation model.

The [Linux harness](../../tests/verification/stream_drop_linux.sh) runs
[direct vectors](../../tests/runner/stream_drop.c) for live, stale and
out-of-range handles with partitioned heaps, different queue splits and
first and repeated resets.
