import Expected.QuicWakeAtContract
import Proofs.QuicPut24Contract
import Std.Tactic.BVDecide

namespace Quic.WakeAt.Registered

open Quic.Baseline Quic.Put24.Contract

theorem deadline_cases (a b : Address) : deadline a b = if a < b then a else b := by
  by_cases h : a < b
  · simp [deadline, h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [deadline, h, Nat.min_eq_right (Nat.le_of_not_gt h)]

theorem noDeadline_ignored (wake : Address) : deadline noDeadline wake = wake := by
  rw [deadline_cases, if_neg]
  change ¬ (2 ^ 64 - 1) < wake.toNat
  have := wake.isLt
  omega

private theorem data_shape (p : Profile) (k : Public) :
    dataAccesses (trace p k) = [⟨.read, k.input, 8⟩, ⟨.read, k.output, 8⟩] ++
      (if k.time < k.wake then [⟨.write, k.output, 8⟩] else []) ++
      (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else []) := by
  cases p <;> by_cases h : k.time < k.wake <;> simp [trace, dataAccesses, earlier, h, Profile.stack]

theorem footprint_from_extents (p : Profile) (k : Public)
    (text : (Region.mk k.entry (fetchExtent p)).Valid) : Footprint p k := by
  constructor
  · intro e he
    obtain ⟨⟨offset, width⟩, site, rfl⟩ := List.mem_map.mp he
    have all : (fetchSites p k).all
        (fun (off, n) => decide (off + n ≤ fetchExtent p ∧ 0 < n)) = true := by
      cases p <;> by_cases h : k.time < k.wake <;> simp [fetchSites, fetchExtent, earlier, h] <;> decide
    have checked := of_decide_eq_true (List.all_eq_true.mp all (offset, width) site)
    exact offset_fits k.entry (fetchExtent p) offset width text checked.1 checked.2
  · intro e he
    rw [data_shape] at he
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · rw [List.mem_append] at he
      rcases he with he | he
      · split at he <;> simp_all
        cases he
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · split at he
        next h =>
          cases List.mem_singleton.mp he
          exact Or.inr (Or.inr ⟨Nat.le_refl _, by rw [h]; exact Nat.le_refl _⟩)
        next => simp at he

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b → a = b)
    (observed : m.Trace)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  have run : m.All (fun load s t => m.Output s t ∧ m.returned load s t ∧ m.status t = some 0) := by
    intro load s events t h actual
    obtain ⟨result, fetched, spec⟩ := replay load s h
    cases unique load s _ _ t result actual fetched
    exact spec
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s events t h actual => (run load s events t h actual).2.2
  · intro load s events t h actual
    rw [(run load s events t h actual).2.2]
    decide
  · exact fun load s events t h actual => (run load s events t h actual).1

  · intro load s events t h actual time wake ht hw
    rw [← ht, ← hw]
    exact (run load s events t h actual).1.2.2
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
    by_cases h : (m.publicKey load s).time < (m.publicKey load s).wake <;>
      by_cases hs : p.stack = 8 <;> simp_all <;> rcases event with rfl | rfl | rfl | rfl <;> simp

end Quic.WakeAt.Registered
