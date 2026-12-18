# quic_frame_close

The [dispatcher contract](../reference/packets.md#function-quic_frame_close)
requires a one-byte frame type. For a transport close the cursor points
past that type. For an application close the cursor includes it. Offsets
in the aligned bounds record refer to the start of the packet.

## Reference and effects

The [reference](../../lean/Reference/QuicFrameClose.lean) uses ETHLIB
`Frame.decodeBody` for RFC 9000 section 19.19. The
[decoder proof](../../lean/Proofs/QuicFrameCloseReference.lean) relates
the three integers to the decoded peer error and checks the reason
length against the remaining bytes. The helper does not read the text.
An incomplete integer or reason returns 2 and preserves all 2,520 bytes
of the connection. A valid close records the peer as the cause and
applies the [draining transition](../../lean/Reference/QuicConnDrain.lean)
from RFC 9000 section 10.2.2. This preserves the local error during
closing and returns zero.

## Linked code and execution

The [link map](../../lean/Expected/QuicFrameCloseLinked.lean) binds
the incoming call from `quic_frames` and both calls to `quic_v3` and
`quic_conn_drain` with their setup and continuation bytes. The
[machine contract](../../lean/Expected/QuicFrameCloseMachine.lean)
requires stable mappings, permissions, the ABI entry state and separation
of the buffers from the code and stack. The proofs establish termination,
the status, connection contents and preservation conditions through
the first return, including calls into the decoder and timer routines.
The result is independent of where the caller places the buffers.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicFrameCloseARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicFrameCloseARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicFrameCloseX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicFrameCloseX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicFrameCloseRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicFrameCloseRISCV64Complete.lean) |

## Resources and disclosure

Including callees and the incoming return address, the stack limits
are 144 bytes on ARM64, 136 on x86-64 and 208 on RV64. The execution
bound is 512 instructions. The [paired traces](../../lean/Expected/QuicFrameCloseDisclosure.lean)
cover control flow and memory access. Public inputs include addresses,
bounds, close kind, encoded widths, reason length, lifecycle and timing
inputs. The error value, triggering frame value and reason text can vary
within these constraints.

The [direct vectors](../../tests/verification/quic_frame_close_vectors.c)
cover both close kinds, variable widths, truncated fields, exact and
excess lengths, connection states and clock values near overflow.
