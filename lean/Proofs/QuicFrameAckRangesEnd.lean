import Proofs.QuicFrameAckAccumulator

namespace Quic.FrameAck.Registered

inductive RangeExit where
  | short
  | invalid (tail : Wire)
  | complete (prior : Nat) (rs : List Range) (tail : Wire)

def RangeExit.result (x : Packet) (delay : Nat) : RangeExit → Outcome
  | .short => .truncated
  | .invalid tail => .frameEncoding (x.wire.length-tail.length)
  | .complete prior rs tail => remaining x delay 0 prior rs tail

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

theorem rangesResult (x : Packet) (delay count prior : Nat) (rs : List Range) (wire : Wire) :
    remaining x delay count prior rs wire = (rangesEnd count prior rs wire).result x delay := by
  induction count generalizing prior rs wire with
  | zero => rfl
  | succ count ih =>
    rw [remaining,additional,rangesEnd]
    cases ref : V2.reference wire with
    | error => rfl
    | ok fields =>
      obtain ⟨n,gap,len,tail⟩ := fields
      by_cases ok : gap+2+len ≤ prior
      · simp only [if_pos ok]
        exact ih _ _ _
      · simp only [if_neg ok]
        rfl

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

def bounded : Nat → Nat → Wire → Prop
  | 0, _, _ => True
  | count+1, prior, wire =>
    plan.fits wire ∧
      match V2.reference wire with
      | .error _ => True
      | .ok (_,gap,len,tail) =>
        if gap+2+len ≤ prior then bounded count (prior-(gap+2)-len) tail else True

end RangePlan
end Quic.FrameAck.Registered
