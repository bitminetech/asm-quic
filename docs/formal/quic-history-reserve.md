# Reserving packet history

The [caller contract](../reference/recovery.md#function-quic_history_reserve)
defines the portable node layout and the two-word request. The
[local reference](../../lean/Reference/QuicHistoryReserve.lean) covers the
send-history storage policy used by the transport. ETHLIB has no model for
this ring, history descriptor or buddy heap. The retention rule supports
[RFC 9002 §5.1](https://www.rfc-editor.org/rfc/rfc9002#section-5.1) and
[§7.6.2](https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2).

## Entry and ownership

The caller supplies the initialized, exclusively held state, a disjoint
16-byte request and the aligned stack. The [layout](../../lean/Expected/QuicHistoryReserveResources.lean)
relates heap ownership, free lists, connection fields, the wrapped ring,
the descriptor and the occupied records to bytes. The caller maintains
send-time ordering and live allocation ownership across calls. No other
writer or callback may intervene. The caller may reuse the stack on return.
Peak stack use is 128 bytes on ARM64, 136 bytes on x86-64 including both
return slots, and 144 bytes on RV64GC.

The loader supplies the [registered images](../../lean/Models/QuicHistoryReserveImages.lean)
at the checked common slide, immutable executable mappings, and the platform
CPU features and ordinary memory permissions in the target statements.
The caller supplies the target ABI arguments, continuation and machine
state. On RV64 this includes the user-mode translation, fetch and ordinary
RAM grants for the pinned Sail model. These are external entry obligations.
The proof begins at the callee entry. The sender owns the later append.

## Result and execution

With sufficient room the state stays unchanged. Under pressure the scan
keeps every history entry from the oldest live ACK-eliciting send time,
including equal timestamps across spaces. If no such packet exists the
retained suffix is empty. The [copy invariant](../../lean/Proofs/QuicHistoryReserveProgress.lean)
preserves unread records during overlapping forward copies. Growth
acquires a block before publication and releases the previous block after
publication. The [outcome proof](../../lean/Proofs/QuicHistoryReserveOutcome.lean)
accounts for allocated payloads, the decoded history, and byte-for-byte
rollback if the request fails. The function produces no OS effects.

The [common statement](../../lean/Expected/QuicHistoryReserveBaseline.lean)
covers existence and every first return, status, state bytes, preserved
registers, the memory frame and the trace. The [simulation](../../lean/Proofs/QuicHistoryReserveBaseline.lean)
includes calls to the checked allocator and release implementations. The
event bound is `4352 + 32 * ring.length + 64 * history.entries.length`.
The [public projection](../../lean/Expected/QuicHistoryReservePublic.lean)
includes buffer addresses, scan geometry, timestamps, eligibility and heap
topology. For the same projection the trace and event costs agree. This
claim concerns modeled observations only.

## Registered targets

| ISA | Expected statements | Proofs | Systems |
|---|---|---|---|
| ARM64 | [ARM64](../../lean/Expected/QuicHistoryReserveARM64.lean) | [Equal](../../lean/Proofs/QuicHistoryReserveARM64Equal.lean) | Linux, macOS, Windows |
| x86-64 | [X86_64](../../lean/Expected/QuicHistoryReserveX86_64.lean) | [Equal](../../lean/Proofs/QuicHistoryReserveX86Equal.lean) | Linux, macOS, Windows |
| RV64GC | [RVBody](../../lean/Expected/QuicHistoryReserveRISCV64.lean) | [Equal](../../lean/Proofs/QuicHistoryReserveRISCV64Equal.lean) | Linux |

Each system uses the corresponding `linux_equal`, `macos_equal` or
`windows_equal` theorem. The [edge proof](../../lean/Proofs/QuicHistoryReserveEdges.lean)
and [linked checker](../../tests/verification/check_nested_calls.py) bind
the incoming setup from `quic_datagram`, calls and continuations, both heap
images, and the RV64 fetch suffix. The checker uses the pinned LLVM tools
and the repository's ELF, PE and Mach-O readers. The [reference vectors](../../tests/verification/QuicHistoryReserveVectors.lean)
mirror the nine calls in the [assembly vectors](../../tests/verification/quic_history_reserve_vectors.c).
