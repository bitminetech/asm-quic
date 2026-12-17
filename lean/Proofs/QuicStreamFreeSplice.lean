import Proofs.QuicStreamFreeDirectory

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

theorem next_inj {j : Nat} (eq : l.next i = l.next j) : i = j := by
  unfold Layout.next Layout.slot StreamAt.slotOffset StreamAt.stride at eq
  omega

theorem incoming_cons (l : Layout) (p j : Nat) (xs : List Nat) :
    incoming l p (j :: xs) = l.next j ∨ ∃ k ∈ xs, incoming l p (j :: xs) = l.next k := by
  induction xs generalizing j p with
  | nil => exact Or.inl rfl
  | cons k rest ih =>
    right
    simp only [incoming, List.foldl_cons] at *
    rcases ih (j := k) (p := l.next j) with e | ⟨a, ha, e⟩
    · exact ⟨k, List.mem_cons_self, e⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

/-- Remove the selected member by changing a single incoming link. No
    order assumption is imposed on the physical indices in the prefix. -/
theorem Links.splice (b : Bounds l start) (h : Links l m p (xs ++ i :: ys))
    (f : Field l p) (unique : (xs ++ i :: ys).Nodup)
    (fresh : ∀ j ∈ xs ++ i :: ys, p ≠ l.next j) :
    Links l ((Write.mk (incoming l p xs) 8 (front ys)).apply m) p (xs ++ ys) := by
  induction xs generalizing p with
  | nil =>
    cases h with
    | cons _ _ _ _ tail =>
      let w : Write := ⟨p, 8, front ys⟩
      have fit := StreamDropRx.readLE_bound m (l.next i) 8
      rw [tail.front_eq] at fit
      refine tail.rebase ((read_write_eq m w).trans (Nat.mod_eq_of_lt fit)) ?_
      intro j hj
      have apart := f.separate b j
      exact ⟨write_other m w _ _ (by unfold WriteApart; dsimp [w]; omega),
        write_other m w _ _ (by unfold WriteApart; dsimp [w]; omega),
        write_other m w _ _ (f.apart b j (fresh j (List.mem_cons_of_mem _ hj)))⟩
  | cons j rest ih =>
    cases h with
    | cons link valid live owner tail =>
      obtain ⟨absent, uniqueTail⟩ := List.nodup_cons.mp unique
      have freshTail : ∀ k ∈ rest ++ i :: ys, l.next j ≠ l.next k := by
        intro k hk eq
        exact absent (next_inj eq ▸ hk)
      have field : Field l (l.next j) := Or.inr ⟨j, valid, rfl⟩
      have step := ih tail field uniqueTail freshTail
      let w := Write.mk (incoming l p (j :: rest)) 8 (front ys)
      have outField : Field l w.offset :=
        Links.incoming_field (xs := rest) (ys := i :: ys) tail field
      have apart := outField.separate b j
      have noAlias : w.offset + 8 ≤ p ∨ p + 8 ≤ w.offset := by
        obtain ⟨k, hk, eq⟩ : ∃ k ∈ j :: rest, w.offset = l.next k := by
          rcases incoming_cons l p j rest with e | ⟨k, hk, e⟩
          · exact ⟨j, List.mem_cons_self, e⟩
          · exact ⟨k, List.mem_cons_of_mem _ hk, e⟩
        rw [eq]
        exact (f.apart b k (fresh k (List.mem_append_left _ hk))).symm
      exact .cons ((write_other m w p 8 noAlias).trans link) valid
        ((write_other m w _ _ (by unfold WriteApart; change w.offset + 8 ≤ _ ∨ _; omega)).trans live)
        ((write_other m w _ _ (by unfold WriteApart; change w.offset + 8 ≤ _ ∨ _; omega)).trans owner)
        step

theorem Directory.splice (h : Directory l m start) :
    Links l ((bypass l).apply m) l.root l.survivors := by
  apply Links.splice h.bounds h.links (Or.inl rfl) h.unique
  intro j _
  have := h.bounds.root_fit
  unfold Layout.next Layout.slot StreamAt.slotOffset
  omega

end Quic.StreamFree
