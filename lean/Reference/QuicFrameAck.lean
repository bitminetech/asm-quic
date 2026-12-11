import Reference.QuicV2

namespace Quic.FrameAck

structure Range where
  smallest : Nat
  largest : Nat
  deriving DecidableEq, Repr

structure Request where
  space : Nat
  delay : Nat
  ranges : List Range
  deriving DecidableEq, Repr

inductive Outcome where
  | truncated
  | frameEncoding (consumed : Nat)
  | protocolViolation (consumed : Nat)
  | ack (consumed : Nat) (request : Request)
  deriving DecidableEq, Repr

def wordMax : Nat := 2^64 - 1

/-- Recovery measures finite elapsed times and optionally caps the delay. -/
def delayMicros (encoded exponent : Nat) : Nat :=
  min wordMax (encoded * 2^exponent)

private def decode (wire : List UInt8) : Option (Nat × List UInt8) :=
  match Vget.reference wire with
  | .error _ => none
  | .ok (_, value, rest) => some (value, rest)

private def decodeECN (wire : List UInt8) : Option (List UInt8) := do
  let (_, wire) ← decode wire
  let (_, wire) ← decode wire
  let (_, wire) ← decode wire
  pure wire

private def additional (size : Nat) (base : Request) (ecn : Bool) :
    Nat → Nat → List Range → List UInt8 → Outcome
  | 0, _, ranges, wire =>
    match (if ecn then decodeECN wire else some wire) with
    | none => .truncated
    | some rest => .ack (size - rest.length) { base with ranges := ranges.reverse }
  | count + 1, priorSmallest, ranges, wire =>
    match V2.reference wire with
    | .error _ => .truncated
    | .ok (_, gap, length, rest) =>
      if gap + 2 + length ≤ priorSmallest then
        let largest := priorSmallest - (gap + 2)
        let smallest := largest - length
        additional size base ecn count smallest (⟨smallest, largest⟩ :: ranges) rest
      else
        .frameEncoding (size - rest.length)

/-- RFC 9000 §19.3. Input starts after the ACK type. Complete ranges are
delivered in descending packet-number order. ECN counters are consumed in the
non-ECN profile. The caller's packet numbers below nextPN are already sent. -/
def reference (wire : List UInt8) (space : Nat) (ecn : Bool)
    (nextPN exponent : Nat) : Outcome :=
  let readHeader := do
    let (largest, wire) ← decode wire
    let (delay, wire) ← decode wire
    let (count, wire) ← decode wire
    pure (largest, delay, count, wire)
  match readHeader with
  | none => .truncated
  | some (largest, delay, count, suffix) =>
    if nextPN ≤ largest then .protocolViolation (wire.length - suffix.length)
    else
      match decode suffix with
      | none => .truncated
      | some (first, rest) =>
        if first ≤ largest then
          let smallest := largest - first
          let request : Request := ⟨space, delayMicros delay exponent, []⟩
          additional wire.length request ecn count smallest [⟨smallest, largest⟩] rest
        else .frameEncoding (wire.length - rest.length)

end Quic.FrameAck
