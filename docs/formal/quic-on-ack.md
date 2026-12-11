# `quic_on_ack` verification receipt

The [independent Lean reference](../../lean/Reference/QuicOnAck.lean) models
an accepted ACK with complete ranges, finite timestamp handling, the
RFC 9002 Appendix A.7 ordering, and the detector input for §6.1. The
[entry requirements](../../lean/Requirements/QuicOnAckEntry.lean) give the
portable state, request and range inputs. [Recovery](../reference/recovery.md)
documents the ECN, range retention, ACK delay and send-side boundaries.

The rebound checkpoint uses linked executable bytes from `8cf85f8`.
The seven-profile [linked checks](../../lean/Proofs/QuicOnAckReboundLinks.lean)
cover the received-frame caller and ten nested edges. The accepted-frame
caller tails have fetched proofs on all seven profiles.
[ARM64](../../lean/Proofs/QuicOnAckARM64Caller.lean),
[x86-64](../../lean/Proofs/QuicOnAckX86Caller.lean),
[Linux RV64](../../lean/Proofs/QuicOnAckRVCallerExecution.lean).

The replay inputs are recorded in the remote runner manifest
`trusted/artifacts-8cf85f8/runners.json`. The independent executable
image and call-edge audit is `integration/on-ack-rfc-linked-8cf85f8.json`
with SHA-256
`23172b0929f95bdd2456c83f98081fb6254ce6ba9726a8d5542b5c41e989df6f`.

The ARM64 scopes cover argument loads, the history loop, ring-record
matching, the RTT eligibility gate, the defensive zero-range return,
and the first empty Handshake ACK through timer entry. The call scopes
cover the pre-ACK underuse snapshot, the exact detector and growth
arguments, and the PTO validation branches. The portable retirement link
uses the named `RecordGoneAck` callee contract.
[Body scopes](../../lean/Proofs/QuicOnAckARM64ReboundBody.lean),
[return and call scopes](../../lean/Proofs/QuicOnAckARM64ReboundReturn.lean),
[retirement composition](../../lean/Proofs/QuicOnAckARM64RetirementLink.lean).

The scoped theorems replayed with Lean 4.29.1 and `leanchecker --fresh`.
Their axioms are within `propext`, `Classical.choice` and `Quot.sound`.

Whole-function equality remains open on all seven profiles. Remaining
work includes the nonempty ARM64 batch update and full call composition,
x86-64 and RV64 body execution beyond the checked boundaries, and
discharging the outstanding callee contracts. The accepted parser-edge
proofs start after parsing with the retained ranges and decoded delay.
The `8cf85f8` parser retained at most 64 ranges and used a word-sized
ACK delay shift. The portable parser at `d473fdc` forwards all decoded
ranges and saturates the delay. Its new call edge has separate
verification obligations.

## RTT provenance update

At `aa70b05`, an accepted range can newly acknowledge a retained
non-eliciting history row whose ACKED bit is clear. The frame's largest
matching row can supply the send time. A newly acknowledged live
ACK-eliciting ring record still supplies the separate eliciting evidence.
History contributes no additional frame retirement or flight accounting.

The [retained history projection](../../lean/Proofs/QuicOnAckRTTProvenance.lean)
checks positive provenance, freshness, coverage and the largest packet
number. Its abstract sent collection includes history-only rows with no
matching live ring key. Removing a history-only packet from the
abstract collection corresponds to setting its ACKED bit in memory.
An implementation-to-full-reference comparison
requires unique keys per space, agreement on timing and classification for
duplicated history and ring records, and retention of every history-only
record the comparison needs. Reserve preserves rows at or after the oldest
live ACK-eliciting send time, including ties and the period before first
RTT. ACK-only rows outside that retained window are outside the projection
when evicted.

The [linked checks for the revised image](../../lean/Proofs/QuicOnAckProvenanceLinks.lean)
check branch and call bytes for all seven `aa70b05` profiles. The
[ARM64 fetched covered-row proof](../../lean/Proofs/QuicOnAckARM64Provenance.lean)
starts after space and range matching and checks the provenance gate,
batch flags, optional exact timestamp store, and following ACKED store.
It leaves the eliciting flag unchanged. The rebased RTT guard separately
checks that eliciting evidence and a finite, forward clock are required
before using the stored timestamp. Whole-function equality and
execution of the new x86-64 and RV64 history instructions remain open.
The earlier fetched caller/body proofs above use the earlier image.

The [focused vectors](../../tests/verification/quic_on_ack_rtt_provenance.c)
passed against byte-identical core text on Linux x86-64, ARM64 and RV64,
and on native macOS ARM64. They exercise the first sample, a send-time tie,
prior ACKED history, wrong space, retired eliciting and missing provenance,
a covered smaller row, and ACK-only batches with and without a prior ACK.
Remote replay receipts are under `quic_on_ack_rfc/linux-focused-aa70b05`
and `quic_on_ack_rfc/macos-arm64-focused-aa70b05`.
