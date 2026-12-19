# quic_frame_new_cid

The [packet contract](../reference/packets.md#function-quic_frame_new_cid)
assigns the external caller responsibility for the packet space and frame
type, the extent of the opened packet, the live connection slot and the
separate outcome. The caller supplies a stable mapping, exclusive access
to writable storage and a valid return address and stack. Packet bytes
may be malformed. Request and packet storage can overlap.

## Behaviour

The [reference](../../lean/Reference/QuicFrameNewCid.lean) applies the
pinned ETHLIB frame decoder and validity predicate after the caller has
consumed type 0x18. The [admission proof](../../lean/Proofs/QuicFrameNewCidAdmission.lean)
tracks the active and spare sequence numbers and the pending retirement.
A rejected admission publishes the protocol error and next offset and
preserves the arena. An invalid body returns status 2 with both arena
and outcome unchanged. The [commit proof](../../lean/Proofs/QuicFrameNewCidCommitView.lean)
covers the entire arena, including zero padding, token copying, promotion
and the order of retirement updates.

## Execution and disclosure

The [machine contract](../../lean/Expected/QuicFrameNewCidMachine.lean)
ranges over first returns for the [ARM64](../../lean/Expected/QuicFrameNewCidARM64Machine.lean),
[x86-64](../../lean/Expected/QuicFrameNewCidX86Machine.lean) and
[RV64](../../lean/Expected/QuicFrameNewCidRISCV64Machine.lean) engines.
The [linked images](../../lean/Expected/QuicFrameNewCidLinked.lean) bind
the argument setup, call from `quic_frames` and continuation. The RV64
fetch window includes two trailing bytes. No path calls another function
or the OS.

The [baseline](../../lean/Proofs/QuicFrameNewCidBaseline.lean) bounds
each execution by 1,024 instructions. Temporary stack storage is 112
bytes on ARM64, 128 on RV64 and 120 on x86-64 below the return address.
The [public inputs](../../lean/Expected/QuicFrameNewCidPublic.lean) fix
the instruction and data access trace, hence every additive event cost.
The ID bytes, reset token, trailing bytes and unrelated arena contents
can vary. The caller protects temporary stack data and volatile registers.

The [vectors](../../tests/verification/quic_frame_new_cid_vectors.c)
exercise truncated fields, admission and retirement decisions, record
contents and guard bytes.
