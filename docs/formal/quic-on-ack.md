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

RFC 9002 §5.1 also has an open production case when the largest newly
acknowledged packet was ACK-only and a different newly acknowledged
packet elicited an ACK. The reference uses the largest packet's send
time. QPH currently records that timestamp, but reserve can evict its
record before the first RTT sample or at a send-time tie. Closing the
production case requires coordinated reserve and ACK ownership and a
fresh proof bound to the resulting bytes.
