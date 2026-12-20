import Proofs.QuicStreamOutGuard
import Proofs.QuicStreamOutGateApply

namespace Quic.StreamOut

def Control.action (c : Control) (flags : UInt64) (room : Nat) (gate : MayElicit.Input) : Action :=
  match c.check flags room with
  | .gate => if MayElicit.allowed {gate with needsReference := 1} then .gate else .skip
  | other => other

theorem control_action (q : Source) (s : State) (c : Control) :
    control q s c = match c.action s.flags (s.room q) s.gate with
      | .skip => s
      | .clear => s.clear c.bit
      | .gate => emitControl q s c := by
  rw [controlDecision,Control.action]
  cases c.check s.flags (s.room q) <;> try rfl
  cases MayElicit.allowed {s.gate with needsReference := 1} <;> rfl

theorem Control.emitting {c : Control} {flags : UInt64} {room : Nat} {gate : MayElicit.Input}
    (go : c.action flags room gate = .gate) :
    c.reserve ≤ room ∧ MayElicit.allowed {gate with needsReference := 1} = true := by
  unfold action at go
  cases h : c.check flags room <;> rw [h] at go <;> try contradiction
  refine ⟨(Control.admission h).2.2,?_⟩
  cases eq : MayElicit.allowed {gate with needsReference := 1} <;> simp [eq] at go ⊢

theorem Control.clearing {c : Control} {flags : UInt64} {room : Nat} {gate : MayElicit.Input}
    (clear : c.action flags room gate = .clear) :
    c = .credit ∧ flags.toBitVec &&& 256 ≠ 0 := by
  unfold action at clear
  cases h : c.check flags room <;> rw [h] at clear <;> try contradiction
  · unfold check at h
    split at h
    · contradiction
    split at h
    · assumption
    split at h <;> contradiction
  · cases eq : MayElicit.allowed {gate with needsReference := 1} <;> simp [eq] at clear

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
end Quic.StreamOut
