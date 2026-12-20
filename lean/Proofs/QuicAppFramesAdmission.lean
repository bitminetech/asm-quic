import Proofs.QuicAppFramesGuard
import Proofs.QuicAppFramesGateApply

namespace Quic.AppFrames

def Control.action (c : Control) (flags : UInt64) (pending : Bool) (room : Nat)
    (gate : MayElicit.Input) : Bool :=
  c.check flags pending room && MayElicit.allowed {gate with needsReference := c.need}

theorem control_action (q : Request) (s : State) (c : Control) :
    control q s c =
      if c.action s.flags s.pending (s.room q) s.gate then emitControl q s c else s := by
  rw [controlDecision,Control.action]
  cases c.check s.flags s.pending (s.room q) <;> rfl

theorem Control.emitting {c : Control} {flags : UInt64} {pending : Bool} {room : Nat}
    {gate : MayElicit.Input} (go : c.action flags pending room gate = true) :
    c.pendingBit flags pending = true ∧ c.reserve ≤ room ∧
      MayElicit.allowed {gate with needsReference := c.need} = true := by
  obtain ⟨want,allow⟩ := Bool.and_eq_true_iff.mp go
  exact ⟨(Control.admission want).1,(Control.admission want).2,allow⟩

namespace Registered
open Quic.HeapFree.Registered (Event)
open MayElicit.Contract (Observations)

theorem costAppend {α : Type} (charge : α → Nat) (xs ys : List (Observation α)) :
    cost charge (xs ++ ys) = cost charge xs + cost charge ys := by
  simp [cost]

theorem costSteps {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [cost] at *; omega

def gateCharge {α : Type} (charge : α → Nat) : Sum Observations α → Nat :=
  Sum.elim List.length charge

theorem costGate {α : Type} (charge : α → Nat) (log : Observations) :
    cost (gateCharge charge) [.nested .admission (.inl log)] = log.length :=
  Nat.add_zero _

end Registered
end Quic.AppFrames
