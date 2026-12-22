import Expected.QuicFrameAckRangesEnd
import Proofs.QuicFrameAckAccumulator

namespace Quic.FrameAck.Registered

def RangeExit.result (x : Packet) (delay : Nat) : RangeExit → Outcome
  | .short => .truncated
  | .invalid tail => .frameEncoding (x.wire.length-tail.length)
  | .complete prior rs tail => remaining x delay 0 prior rs tail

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

namespace RangePlan
variable {α : Type} (plan : RangePlan α)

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
