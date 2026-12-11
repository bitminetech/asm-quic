import Expected.QuicHandleContract
import Proofs.QuicPut24Contract

namespace Quic.Handle.Registered

open Quic.Baseline Quic.Put24.Contract

private theorem data_shape (p : Profile) (k : Public) :
    dataAccesses (trace p k) =
      [⟨.read, k.slot, 8⟩, ⟨.read, k.table, 8⟩, ⟨.read, k.generation, 4⟩,
       ⟨.read, k.stride, 8⟩, ⟨.write, k.output, 8⟩] ++
      (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else []) := by
  cases h : k.stream <;> cases p <;> simp [trace, instructionSites, h, dataAccesses, Profile.stack]

theorem footprint_from_extents (p : Profile) (k : Public)
    (text : (Region.mk k.entry (fetchExtent p)).Valid) : Footprint p k := by
  constructor
  · intro e he
    unfold fetches at he
    obtain ⟨off, atSite, he⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨offset, width⟩, site, rfl⟩ := List.mem_map.mp he
    have all : ((instructionSites p k.stream).flatMap (fetchSites p)).all
        (fun (a, n) => decide (a + n ≤ fetchExtent p ∧ 0 < n)) = true := by
      cases h : k.stream <;> cases p <;> decide
    have bound := of_decide_eq_true (List.all_eq_true.mp all (offset, width)
      (List.mem_flatMap.mpr ⟨off, atSite, site⟩))
    exact offset_fits k.entry (fetchExtent p) offset width text bound.1 bound.2
  · intro e he
    rw [data_shape] at he
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | he
    · exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at he
      next h =>
        cases List.mem_singleton.mp he
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, by rw [h]; exact Nat.le_refl _⟩)))
      next => simp at he

private theorem leaf_equal (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b → a = b)
    (observed : m.Trace)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.LeafRequirements := by
  have run : m.All (fun load s t => m.Output s t ∧ m.returned load s t ∧ m.status t = some 0) := by
    intro load s events t h actual
    obtain ⟨result, fetched, spec⟩ := replay load s h
    cases unique load s _ _ t result actual fetched
    exact spec
  unfold Machine.LeafRequirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s events t h actual => (run load s events t h actual).2.2
  · intro load s events t h actual
    rw [(run load s events t h actual).2.2]
    decide
  · exact fun load s events t h actual => (run load s events t h actual).1
  · intro load s events t h actual v same i hi
    rw [← same]
    exact (run load s events t h actual).1.2.2 i hi
  · intro load s events t h actual failed
    exact (failed (run load s events t h actual).2.2).elim
  · intro load s events t h actual
    obtain ⟨out, _, status⟩ := run load s events t h actual
    exact ⟨status, out⟩
  · exact fun load s _ _ h _ => bounded load s h
  · exact fun load s events t h actual => (run load s events t h actual).2.1
  · constructor
    · intro load s h
      obtain ⟨t, fetched, _⟩ := replay load s h
      exact ⟨t, fetched⟩
    · intro load s events t h actual
      rw [observed load s events t h actual]
  · exact ⟨observed, fun _ _ _ same => congrArg _ same⟩
  · intro load s events t h actual
    obtain ⟨out, _, status⟩ := run load s events t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e event
    rw [data_shape] at event
    simp only [List.cons_append, List.nil_append, List.mem_cons] at event
    rcases event with rfl | rfl | rfl | rfl | rfl | event
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split at event
      next =>
        cases List.mem_singleton.mp event
        exact Or.inl rfl
      next => simp at event

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b → a = b)
    (observed : m.Trace)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  exact leaf_equal m replay unique observed bounded

end Quic.Handle.Registered
