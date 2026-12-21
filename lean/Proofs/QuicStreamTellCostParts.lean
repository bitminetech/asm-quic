import Proofs.QuicStreamTellCosts

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)

theorem costDataParts {α β γ : Type} (pre mid : List Event) (rs : List (Observation (α ⊕ (β ⊕ γ))))
    (xs : List (Observation (β ⊕ γ))) (ys : List (Observation γ))
    (w : α → Nat) (v : β → Nat) (u : γ → Nat)
    {a b c d e : Nat}
    (h₁ : pre.length ≤ a) (h₂ : cost (Sum.elim w (Sum.elim v u)) rs ≤ b)
    (h₃ : mid.length ≤ c) (h₄ : cost (Sum.elim v u) xs ≤ d) (h₅ : cost u ys ≤ e) :
    cost (Sum.elim w (Sum.elim v u)) (((pre.map Observation.step ++ rs) ++
        mid.map Observation.step) ++ (injectLog Sum.inr xs ++ injectLog (fun x => Sum.inr (Sum.inr x)) ys)) ≤
      a+b+c+(d+e) := by
  rw [costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costInject,costInject]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) (Nat.add_le_add h₄ h₅)

theorem costDeliveryParts {α : Type} (w : α → Nat) (xs ys : List (Observation α)) (pre post : List Event)
    {a b c d : Nat} (h₁ : cost w xs ≤ a) (h₂ : cost w ys ≤ b)
    (h₃ : pre.length ≤ c) (h₄ : post.length ≤ d) :
    cost w (((xs ++ ys) ++ pre.map Observation.step) ++ post.map Observation.step) ≤ a+b+c+d := by
  rw [costAppend,costAppend,costAppend,costSteps,costSteps]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄

theorem costNestedParts {α β : Type} (w : α → Nat) (f : β → α) (pre : List Event)
    (tail : List (Observation β)) {a b : Nat}
    (h₁ : pre.length ≤ a) (h₂ : cost (w ∘ f) tail ≤ b) :
    cost w (pre.map Observation.step ++ injectLog f tail) ≤ a+b := by
  rw [costAppend,costSteps,costInject]
  exact Nat.add_le_add h₁ h₂

end Quic.StreamTell.Registered
