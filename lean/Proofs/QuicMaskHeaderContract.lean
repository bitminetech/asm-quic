import Expected.QuicMaskHeaderContract
import Proofs.QuicPut24Contract

namespace Quic.MaskHeader.Registered

open Quic.Baseline Quic.Put24.Contract

private theorem data_shape (p : Profile) (k : Public) :
    dataAccesses (trace p k) = [⟨.read, k.window, 8⟩, ⟨.read, k.width, 8⟩,
      ⟨.read, k.mask, 8⟩, ⟨.write, k.window, 8⟩] ++
      (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else []) := by
  cases p <;> rfl

theorem footprint_from_extent (p : Profile) (k : Public)
    (text : (Region.mk k.entry (fetchExtent p)).Valid) : Footprint p k := by
  constructor
  · intro e he
    obtain ⟨⟨offset, width⟩, site, rfl⟩ := List.mem_map.mp he
    have all : (fetchSites p).all
        (fun (off, n) => decide (off + n ≤ fetchExtent p ∧ 0 < n)) = true := by
      cases p <;> decide
    have checked := of_decide_eq_true (List.all_eq_true.mp all (offset, width) site)
    exact offset_fits k.entry (fetchExtent p) offset width text checked.1 checked.2
  · intro e he
    rw [data_shape] at he
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | he
    · exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at he
      next h =>
        cases List.mem_singleton.mp he
        exact Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, by rw [h]; exact Nat.le_refl _⟩))
      next => simp at he

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b →
      left = right ∧ a = b)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  have run : ∀ load s events t, m.admitted load s → m.fetched load s events t →
      events = trace p (m.publicKey load s) ∧ m.Output s t ∧
        m.returned load s t ∧ m.status t = some 0 := by
    intro load s events t h actual
    obtain ⟨result, fetched, spec⟩ := replay load s h
    obtain ⟨schedule, same⟩ := unique load s _ _ t result actual fetched
    exact ⟨schedule, same ▸ spec⟩
  have observed : ∀ load s events t, m.admitted load s → m.fetched load s events t →
      events = trace p (m.publicKey load s) := fun load s events t h actual => (run load s events t h actual).1
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s es t h actual => (run load s es t h actual).2.2.2
  · intro load s es t h actual
    rw [(run load s es t h actual).2.2.2]
    decide
  · intro load s es t h actual
    exact (run load s es t h actual).2.1
  · intro load s a other b es fs h ha fetched fetchedOther same
    obtain ⟨_, out, _, status⟩ := run load s es a h fetched
    obtain ⟨_, outOther, _, statusOther⟩ := run load other fs b ha fetchedOther
    constructor
    · rw [status, statusOther]
    · intro i hi
      rw [out.2.2 i hi, outOther.2.2 i hi, same]
  · intro load s es t h actual failed
    exact (failed (run load s es t h actual).2.2.2).elim
  · exact fun load s es t h actual => (run load s es t h actual).2.1.2.1
  · exact fun load s _ _ h _ => bounded load s h
  · exact fun load s es t h actual => (run load s es t h actual).2.2.1
  · constructor
    · intro load s h
      obtain ⟨t, fetched, _⟩ := replay load s h
      exact ⟨t, fetched⟩
    · intro load s es t h actual
      rw [observed load s es t h actual]
      simp [trace, List.length_map]
  · refine ⟨observed, ?_⟩
    intro load s a other b es fs h ha first second same
    rw [observed load s es a h first, observed load other fs b ha second, same]
  · intro load s es t h actual
    obtain ⟨_, out, _, status⟩ := run load s es t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e event
    rw [data_shape] at event
    simp only [List.cons_append, List.nil_append, List.mem_cons] at event
    rcases event with rfl | rfl | rfl | rfl | event
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split at event
      next =>
        cases List.mem_singleton.mp event
        exact Or.inl rfl
      next => simp at event

end Quic.MaskHeader.Registered
