import Proofs.QuicFramesOutCost

namespace Quic.FramesOut.Registered

theorem costRelabel {α β : Type} (charge : β → Nat) (prior : α → Nat)
    (f : α → β) (agree : ∀ x, charge (f x) = prior x) (xs : List (Observation α)) :
    cost charge (xs.map (relabel f)) = cost prior xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [cost,List.map_cons,List.sum_cons,relabel,agree] at ih ⊢ <;> rw [ih]

theorem OnlyCalls.reindex {α β : Type} {permit : Callee → Prop}
    {xs : List (Observation α)} (h : OnlyCalls permit xs) (f : α → β) :
    OnlyCalls permit (xs.map (relabel f)) := by
  intro k x mem
  obtain ⟨y,hit,eq⟩ := List.mem_map.mp mem
  cases y with
  | step _ => contradiction
  | nested j z =>
    cases eq
    exact h k z hit

end Quic.FramesOut.Registered
