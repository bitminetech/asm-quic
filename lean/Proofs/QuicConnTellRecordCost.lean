import Proofs.QuicConnTellCosts

namespace Quic.ConnTell.Registered
open Quic.HeapFree.Registered (Event)

theorem nestedSteps {α : Type} {k : Callee} {e : α} {es : List Event} :
    Observation.nested k e ∉ es.map Observation.step := by
  intro h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  cases eq

theorem copyPairBound {α β : Type} (weight : β → Nat) (pre mid post : List Event)
    (first second : Event) (xs ys : List α) (n : Nat)
    (a : pre.length ≤ 12) (b : mid.length ≤ 8) (c : post.length ≤ 4)
    (size : n ≤ 128) (h₁ : xs.length ≤ 7*32+9) (h₂ : ys.length ≤ 7*n+9) :
    cost (Sum.elim List.length weight) (pre.map Observation.step ++
      [.step first,.nested .copy (.inl xs)] ++ mid.map Observation.step ++
      [.step second,.nested .copy (.inl ys)] ++ post.map Observation.step) ≤ 1164 := by
  rw [costAppend,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps]
  change pre.length + (1 + (xs.length + 0)) + mid.length + (1 + (ys.length + 0)) + post.length ≤ 1164
  omega

end Quic.ConnTell.Registered
