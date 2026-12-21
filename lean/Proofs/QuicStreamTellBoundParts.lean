import Proofs.QuicStreamTellCostParts

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)

theorem costSuffix {α : Type} (w : α → Nat) (xs : List (Observation α)) (tail : List Event)
    {a b : Nat} (h₁ : cost w xs ≤ a) (h₂ : tail.length ≤ b) :
    cost w (xs ++ tail.map Observation.step) ≤ a+b := by
  rw [costAppend,costSteps]
  exact Nat.add_le_add h₁ h₂

theorem costWrapped {α : Type} (w : α → Nat) (pre : List Event)
    (xs : List (Observation α)) (tail : List Event)
    {a b c : Nat} (h₁ : pre.length ≤ a) (h₂ : cost w xs ≤ b) (h₃ : tail.length ≤ c) :
    cost w ((pre.map Observation.step ++ xs) ++ tail.map Observation.step) ≤ a+b+c := by
  rw [costAppend,costAppend,costSteps,costSteps]
  exact Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃

end Quic.StreamTell.Registered
