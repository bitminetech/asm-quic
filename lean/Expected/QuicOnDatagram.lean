import Reference.QuicOnDatagram

namespace Quic.OnDatagram

/-- RFC 9002 A.6 receive-side transition with the local full-datagram admission. -/
def ReceiveTransition : Prop :=
  ∀ r : Receipt, requestsRetiming r = true ↔
    ∃ before, r.firstMatch = some before ∧ r.liveAfterPackets = true ∧
      before.server = true ∧ before.validated = false ∧
      3 * before.received < before.sent + maxDatagram ∧
      (r.validatedAfterPackets = true ∨
       r.sentAfterPackets + maxDatagram ≤ 3 * (before.received + r.byteCount))

/-- Attribution is supplied by packet classification, with the selected connection
credited once for the complete datagram. -/
def ReceiveAttribution : Prop :=
  ∀ (r : Receipt) (n : Nat), creditedBytes r = some n ↔
    ∃ before, r.firstMatch = some before ∧ n = before.received + r.byteCount

/-- The two-limb test is the exact widened inequality, including boundary carries. -/
def WidenedCredit (comparison : Nat → Nat → Bool) : Prop :=
  ∀ (received sent : Nat), comparison received sent = true ↔
    3 * received < sent + maxDatagram

end Quic.OnDatagram
