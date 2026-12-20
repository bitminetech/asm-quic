# quic_app_frames

The [application frame writer](../reference/packets.md#function-quic_app_frames)
tries five controls in order. It then traverses the connection's stream
chain. The [reference](../../lean/Reference/QuicAppFrames.lean) carries
the committed bytes, recovery slots, packet record and connection credit
between visits. Each assigned stream can spend only the remaining credit
and room. A slot with no stream ID consumes neither.

## Controls and recovery

PATH_RESPONSE echoes the eight challenge bytes without claiming a
recovery slot. A committed RETIRE_CONNECTION_ID stores its full 62-bit
sequence in the second word of the reference. The
[loss handler](../reference/recovery.md#function-quic_ref_lost) reads
that word when it requeues the retirement. The linked regression test
passes each emitted retirement through the loss handler, including
sequences at and above 2³².

The [accounting proof](../../lean/Proofs/QuicAppFrames.lean) bounds the
reported advance by the requested room and the recovery count by six.
The [delivery proof](../../lean/Proofs/QuicAppFramesDelivery.lean)
relates the completed memory to the control flags, pending retirement,
charged credit, stream updates, all 160 packet record bytes, the
advance word, leading skip and exact committed wire bytes. Only the
reported prefix from `output + skip` may be transmitted. The rest of
the output may contain provisional payload.

## Execution and disclosure

The [link checker](../../tests/verification/check_app_frames_linked.py)
matches the call from `quic_frames_out` and all 19 nested call sites
to the linked runner. It checks the admission gate's ring dependency
against that same artifact. Each stream lookup uses the next index in
the original finite chain. The [memory proof](../../lean/Proofs/QuicAppFramesWriterStep.lean)
uses distinct indices and queue ownership to preserve later slots.

The [machine contract](../../lean/Expected/QuicAppFramesMachine.lean)
requires a unique first return with status zero, ABI restoration and a
checked execution trace. Its instruction bound starts at 1,243, adds
22 per slot and adds `168 × arena size + 48 × queue.written + 6412`
per assigned stream, including nested calls. Sizes are in bytes.

Two executions may have different challenge bytes and stream payloads.
They agree on the layout, code locations, request words, packet record,
control and stream metadata and public headers identified by the
queue loans. The [paired visit proof](../../lean/Proofs/QuicAppFramesPairedVisit.lean)
propagates that agreement across each stream. The resulting traces
agree on instruction and memory accesses, including nested calls.
This establishes equality for costs determined by these traces.

| Targets | Expected machine | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicAppFramesX86Machine.lean) | [Equal](../../lean/Proofs/QuicAppFramesX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicAppFramesARM64Machine.lean) | [Equal](../../lean/Proofs/QuicAppFramesARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicAppFramesRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicAppFramesRISCV64Equal.lean) |

The [examples](../../lean/Proofs/QuicAppFramesWitness.lean) supply
concrete linked destinations, geometry, input memory, ownership and
reference outcomes for a successful send and a full recovery record.
They vary the private bytes in both cases. Execution assumes a loaded
guest satisfying the ISA and memory grants.

The [Lean generator](../../tests/verification/QuicAppFramesReferenceVectors.lean)
produces 1,808 records covering all eight skips, room boundaries,
control combinations, stream states and retirement widths. The
[linked test](../../tests/verification/check_app_frames_linked_vectors.py)
checks the fetch digest and runs each target's extracted core bytes
under Linux using the [C harness](../../tests/verification/quic_app_frames_vectors.c).
