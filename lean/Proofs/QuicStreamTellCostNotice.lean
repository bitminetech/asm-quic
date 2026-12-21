import Proofs.QuicStreamTellCosts

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)

theorem costNotice {α β γ : Type} (rs : List (Observation (α ⊕ (β ⊕ γ))))
    (xs : List (Observation (β ⊕ γ))) (ys : List (Observation γ)) (post : List Event)
    (w : α → Nat) (v : β → Nat) (u : γ → Nat)
    {a b c d : Nat} (h₁ : cost (Sum.elim w (Sum.elim v u)) rs ≤ a)
    (h₂ : cost (Sum.elim v u) xs ≤ b) (h₃ : cost u ys ≤ c) (h₄ : post.length ≤ d) :
    cost (Sum.elim w (Sum.elim v u)) ((rs ++ (injectLog Sum.inr xs ++
        injectLog (fun x => Sum.inr (Sum.inr x)) ys)) ++ post.map Observation.step) ≤ a+(b+c)+d := by
  rw [costAppend,costAppend,costAppend,costSteps,costInject,costInject]
  exact Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)) h₄

end Quic.StreamTell.Registered
