import Proofs.QuicFrameAckFirstResult

namespace Quic.FrameAck.Registered

theorem missingTriple {x : Packet} (h : triple x.wire = none) : x.result = .truncated := by
  unfold Packet.result reference
  change (show Outcome from match triple x.wire with
    | none => .truncated
    | some (largest, delay, count, suffix) =>
      if x.nextPN.toNat ≤ largest then .protocolViolation (x.wire.length - suffix.length)
      else match decode suffix with
      | none => .truncated
      | some (first, rest) =>
        if first ≤ largest then
          additional x.wire.length ⟨x.q.space.toNat, delayMicros delay x.exponent.toNat, []⟩ x.ecn count
            (largest - first) [⟨largest - first, largest⟩] rest
        else .frameEncoding (x.wire.length - rest.length)) = _
  rw [h]

theorem missingFirst {x : Packet} {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sent : largest < x.nextPN.toNat)
    (h : decode suffix = none) : x.result = .truncated := by
  rw [afterTriple full sent,h]

end Quic.FrameAck.Registered
