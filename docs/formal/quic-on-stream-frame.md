# quic_on_stream_frame

The [receive contract](../reference/streams.md#function-quic_on_stream_frame)
applies one decoded STREAM frame to a connection. It reports protocol
errors through the outcome buffer and returns status zero.

## Reference

The [reference](../../lean/Reference/QuicOnStreamFrame.lean) relates the
exclusive end to the pinned ETHLIB STREAM validity predicate. It checks
the sum before narrowing. An end at or above 2^62 produces
FLOW_CONTROL_ERROR and offset zero without changing the arena. Otherwise
the wrapper selects the peer stream and checks whether reception has
finished. For an active stream it applies receive limits and final size
before clipping the delivered prefix. A nonempty suffix goes to segment
insertion. The wrapper preserves the selected offset even on insertion
failure.

## Machine statements

The [expected requirements](../../lean/Expected/QuicOnStreamFrameMachine.lean)
cover all permitted executions through the first return. The
[linked images](../../lean/Expected/QuicOnStreamFrameLinked.lean) bind
the call from `quic_frame_stream` and the setup, call and continuation
for [peer selection](quic-peer-stream.md),
[receive limits](../reference/streams.md#function-quic_rx_limits) and
[segment insertion](quic-segment-add.md). Each nested execution uses
the child's checked result, frame, trace and return address.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnStreamFrameARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnStreamFrameARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicOnStreamFrameX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicOnStreamFrameX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicOnStreamFrameRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicOnStreamFrameRISCV64Complete.lean) |

## Resources and observations

The [contract](../../lean/Expected/QuicOnStreamFrameContract.lean)
separates the arena, outcome and stack from the read-only inputs and
executable code. Including nested returns and child frames, the stack
bounds are 312 bytes on x86-64, 368 on ARM64 and 416 on RV64.
The execution bound includes the peer lookup loop budget, nine steps
per directory slot, 512 fixed steps and the segment insertion budget.

The public inputs include buffer geometry, peer directory information
and the frame span. The completion flag, credit state, clipped request,
receive intervals and allocator metadata are required only on the paths
that use them. The [schedule proof](../../lean/Proofs/QuicOnStreamFrameAnswers.lean)
gives paired executions the same sequence of segment moves. Equal public
inputs imply equal instruction and address traces even when the payload
bytes differ.

The [direct vectors](../../tests/verification/quic_on_stream_frame_vectors.c)
exercise rejection, selection, credit checks and receive queue updates.
