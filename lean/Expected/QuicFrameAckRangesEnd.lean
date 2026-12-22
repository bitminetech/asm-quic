import Expected.QuicFrameAckAccumulator

namespace Quic.FrameAck.Registered

inductive RangeExit where
  | short
  | invalid (tail : Wire)
  | complete (prior : Nat) (rs : List Range) (tail : Wire)

def rangesEnd : Nat → Nat → List Range → Wire → RangeExit
  | 0, prior, rs, wire => .complete prior rs wire
  | count+1, prior, rs, wire =>
    match V2.reference wire with
    | .error _ => .short
    | .ok (_,gap,len,tail) =>
      if gap+2+len ≤ prior then
        let hi := prior-(gap+2)
        rangesEnd count (hi-len) (⟨hi-len,hi⟩::rs) tail
      else .invalid tail

structure RangePlan (α : Type) where
  test : List α
  gap : Wire → List α
  width : Nat → Nat → Nat → Nat → List α
  fits : Wire → Prop

namespace RangePlan
variable {α : Type} (plan : RangePlan α)

def log : Nat → Nat → Nat → Wire → List α
  | 0, _, _, _ => plan.test
  | count+1, prior, index, wire =>
    plan.test ++ (plan.gap wire ++
      match V2.reference wire with
      | .error _ => []
      | .ok (_,gap,len,tail) =>
        plan.width index prior gap len ++
          if gap+2+len ≤ prior then log count (prior-(gap+2)-len) (index+1) tail else [])

end RangePlan
end Quic.FrameAck.Registered
