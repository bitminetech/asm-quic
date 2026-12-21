import Proofs.QuicFrameAckPacket

namespace Quic.FrameAck.Registered

theorem afterTriple {x : Packet} {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix))
    (sent : largest < x.nextPN.toNat) :
    x.result = match decode suffix with
      | none => .truncated
      | some (first, rest) =>
        if first ≤ largest then
          additional x.wire.length ⟨x.q.space.toNat, delayMicros delay x.exponent.toNat, []⟩ x.ecn count
            (largest - first) [⟨largest - first, largest⟩] rest
        else .frameEncoding (x.wire.length - rest.length) := by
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
  rw [full]
  simp only [if_neg (Nat.not_le_of_gt sent)]

theorem firstTooLong {x : Packet} {largest delay count first : Nat} {suffix tail : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sent : largest < x.nextPN.toNat)
    (one : decode suffix = some (first,tail)) (bad : largest < first) :
    x.result = .frameEncoding (x.wire.length-tail.length) := by
  rw [afterTriple full sent,one]
  simp only [if_neg (Nat.not_le_of_gt bad)]

theorem startPrefix {x : Packet} {largest delay count first : Nat} {suffix tail : Wire}
    (size : x.wire.length ≤ 1504) (full : triple x.wire = some (largest,delay,count,suffix))
    (sent : largest < x.nextPN.toNat)
    (one : decode suffix = some (first,tail)) (ok : first ≤ largest) :
    Prefix x.wire.length x.nextPN.toNat (largest-first) [⟨largest-first,largest⟩] tail := by
  have head := triple_fields full
  refine ⟨size,?_,.first (Nat.sub_le _ _) sent head.first⟩
  have := head.progress
  have := (decode_field one).positive
  simp only [List.length_cons,List.length_nil]
  omega

end Quic.FrameAck.Registered
