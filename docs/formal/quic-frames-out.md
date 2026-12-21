# quic_frames_out

The [packet frame writer](../reference/packets.md#function-quic_frames_out)
receives the start of the frame area as an offset into a datagram. It
reserves the last 16 bytes for authentication. The
[reference](../../lean/Reference/QuicFramesOut.lean) selects a close
frame when closing. Otherwise it considers ACK, CRYPTO, application
frames and PING in that order. Each stage inherits the committed bytes,
remaining room, packet flags and recovery references of its predecessor.

## Execution and disclosure

The [machine contract](../../lean/Expected/QuicFramesOutMachine.lean)
requires a unique first return, zero status, restoration of the core ABI
and preservation of memory outside the permitted writes. The committed
prefix ends at or before byte 1,184. Only the reported frame bytes can
be sent. Uncommitted room can contain provisional stream data. The
writer cannot consume a seventh recovery slot. CRYPTO progress stays
within the send buffer and new connection credit usage stays within
the advertised limit.

The [link checker](../../tests/verification/check_frames_out_linked.py)
matches the incoming call from `quic_packet_build` and 14 calls to ten
callees against the same linked runner. The machine proof uses each
callee's contract at its resolved site. The
[budget](../../lean/Expected/QuicFramesOutBudget.lean) charges 14,300
instructions plus 32 per slot and the application writer's stream scan
bound, including nested executions.

Two runs agree on the layout, call addresses, request, public scheduling
data, the 160 packet record bytes and the designated queue headers.
Challenge, CRYPTO and stream payload bytes may differ. The paired
execution proof gives identical instruction and memory access traces,
including child observations. Any cost function of that trace agrees
between the runs.

| Targets | Expected machine | Proof |
| --- | --- | --- |
| Linux, macOS and Windows x86-64 | [Machine](../../lean/Expected/QuicFramesOutX86Machine.lean) | [Equal](../../lean/Proofs/QuicFramesOutX86Equal.lean) |
| Linux, macOS and Windows ARM64 | [Machine](../../lean/Expected/QuicFramesOutARM64Machine.lean) | [Equal](../../lean/Proofs/QuicFramesOutARM64Equal.lean) |
| Linux RV64GC | [Machine](../../lean/Expected/QuicFramesOutRISCV64Machine.lean) | [Equal](../../lean/Proofs/QuicFramesOutRISCV64Equal.lean) |

## Concrete checks

The [linked examples](../../lean/Proofs/QuicFramesOutExamples.lean)
supply resolved destinations, input memory, geometry and queue loans
for both a successful send and a full reference table. They check the
result with payloads 0x5a and 0xc3. The execution theorems assume the
ISA loading and memory grants.

The [Lean generator](../../tests/verification/QuicFramesOutReferenceVectors.lean)
produces 2,448 cases across three packet spaces, including exact room
thresholds, recovery limits and close errors up to 2⁶² − 1. The
[linked test](../../tests/verification/check_frames_out_linked_vectors.py)
checks the image digest and executes each runner's extracted core bytes
on Linux. The [harness](../../tests/verification/quic_frames_out_vectors.c)
checks the wire bytes, packet record and state changes with two fills.
