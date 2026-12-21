import Proofs.QuicStreamTellCosts

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)

theorem costFive {α β γ : Type} (pre post : List Event) (rs : List (Observation (α ⊕ (β ⊕ γ))))
    (xs : List (Observation (β ⊕ γ))) (ys : List (Observation γ))
    (w : α → Nat) (v : β → Nat) (u : γ → Nat)
    {a b c d e : Nat}
    (h₁ : pre.length ≤ a) (h₂ : cost (Sum.elim w (Sum.elim v u)) rs ≤ b)
    (h₃ : cost (Sum.elim v u) xs ≤ c) (h₄ : cost u ys ≤ d) (h₅ : post.length ≤ e) :
    cost (Sum.elim w (Sum.elim v u)) ((((pre.map Observation.step ++ rs) ++
        injectLog Sum.inr xs) ++ injectLog (fun x => Sum.inr (Sum.inr x)) ys) ++
        post.map Observation.step) ≤ a+b+c+d+e := by
  rw [costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costInject,costInject]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄) h₅

end Quic.StreamTell.Registered
