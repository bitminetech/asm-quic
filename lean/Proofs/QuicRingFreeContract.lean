import Expected.QuicRingFreeContract
import Proofs.QuicPut24Contract

namespace Quic.RingFree.Registered

open Quic.Baseline Quic.Put24.Contract

private theorem data_shape (p : Profile) (k : Public) :
    dataAccesses (trace p k) =
      [⟨.read, k.input + 0x8a8, 8⟩, ⟨.read, k.input + 0x898, 8⟩, ⟨.write, k.output, 8⟩] ++
      (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else []) := by
  cases p <;> rfl

theorem footprint_from_extents (p : Profile) (k : Public)
    (text : (Region.mk k.entry (textSize p)).Valid)
    (input : (Region.mk k.input 2224).Valid)
    (_output : (Region.mk k.output 8).Valid)
    (_stack : p.stack = 8 → (Region.mk k.stack 8).Valid) :
    Footprint p k := by
  constructor
  · intro e he
    obtain ⟨⟨offset, width⟩, site, rfl⟩ := List.mem_map.mp he
    apply offset_fits k.entry (textSize p) offset width text
    all_goals
      cases p <;> simp only [fetchSites, List.mem_cons, List.not_mem_nil, or_false] at site <;>
        rcases site with h | h | h | h | h | h | h <;> cases h <;> decide
  · intro e he
    rw [data_shape] at he
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with h | h | h | he
    · subst e
      exact Or.inl (offset_fits k.input 2224 0x8a8 8 input (by decide) (by decide))
    · subst e
      exact Or.inl (offset_fits k.input 2224 0x898 8 input (by decide) (by decide))
    · subst e
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at he
      next h =>
        have hmem : e = ⟨.read, k.stack, 8⟩ := List.mem_singleton.mp he
        subst e
        exact Or.inr ⟨Nat.le_refl _, by rw [h]; exact Nat.le_refl _⟩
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
  · intro load s events t h actual v same i hi
    rw [← same]
    exact (run load s events t h actual).1.2 i hi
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
      cases p <;> rfl
  · exact ⟨observed, fun _ _ _ same => congrArg _ same⟩
  · intro load s events t h actual
    obtain ⟨out, _, status⟩ := run load s events t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e event
    rw [data_shape] at event
    simp only [List.cons_append, List.nil_append, List.mem_cons] at event
    rcases event with rfl | rfl | rfl | event
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split at event
      · cases List.mem_singleton.mp event
        exact Or.inl rfl
      · simp at event

end Quic.RingFree.Registered
