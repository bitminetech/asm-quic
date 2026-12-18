# quic_record_sent

The [caller](../reference/recovery.md#function-quic_record_sent) supplies
the exclusive state arena and an aligned, stable 144-byte request. The
[entry conditions](../../lean/Requirements/QuicRecordSent.lean) require
space for one more sent record, a valid packet number and space, at most
six initialized references and room for the applicable counter updates.

## Reference and effects

The [local reference](../../lean/Reference/QuicRecordSent.lean) applies
RFC 9002 Appendix A.5 to the repository's ring and packet layouts.
It increments the ring count, writes the packet number, send time and
packed metadata, and copies 16 bytes per initialized reference. The
unused bytes of the slot retain their values. In-flight packets add
their size to the connection's flight counter. An ACK-eliciting packet
also increments the selected space's outstanding count, updates its
last send time, and runs the RFC 9002 loss timer on that updated state.
The routine returns zero. It retains no borrowed storage.

## Linked code and execution

The [link map](../../lean/Expected/QuicRecordSentLinked.lean) binds the
call from `quic_packet_finish` and the four calls to `quic_record_at`,
`quic_copy`, `quic_space` and `quic_set_loss_timer`. The caller finishes
sealing before it reuses two expired fields for the request. The linked
checks compare the setup, call destinations and continuation bytes
against the runner and the callee records for the same artifact.

The [machine contract](../../lean/Expected/QuicRecordSentMachine.lean)
covers every admitted execution through the first return. Each target
requires the ABI entry state, executable images and ordinary memory
permissions for its buffers and private stack. The RV64 platform
supplies stable address translation and physical access for the timer
at the actual nested entry. The proof establishes the register values,
memory layout, input snapshot, call and return locations and uses the
checked timer theorem to derive the effect and the trace.

| ISA | Expected statements | Proofs |
|---|---|---|
| ARM64 | [Linux, macOS, Windows](../../lean/Expected/QuicRecordSentARM64Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicRecordSentARM64Complete.lean) |
| x86-64 | [Linux, macOS, Windows](../../lean/Expected/QuicRecordSentX86Machine.lean) | [linux_equal, macos_equal, windows_equal](../../lean/Proofs/QuicRecordSentX86Complete.lean) |
| RV64 | [Linux](../../lean/Expected/QuicRecordSentRISCV64Machine.lean) | [linux_equal](../../lean/Proofs/QuicRecordSentRISCV64Complete.lean) |

## Resources and disclosure

Including nested calls, reserve 176 bytes below the entry stack pointer
on ARM64, 152 on x86-64 and 192 on RV64. The x86-64 caller also supplies
the incoming return slot. The execution bound is 640 instructions plus
seven per copied byte. Public observations depend on buffer and code
addresses, connection and ring offsets, reference count, flight and
eliciting decisions, and, for an eliciting packet, the space offset and
timer inputs. The paired trace proofs cover instruction addresses and
memory accesses, including the nested calls.

The [direct vectors](../../tests/verification/quic_record_sent_vectors.c)
exercise the linked routine and check the resulting bytes.
