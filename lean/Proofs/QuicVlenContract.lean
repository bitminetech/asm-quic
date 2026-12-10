import Expected.QuicVlenContract
import Proofs.QuicPut24Contract
import Proofs.QuicVlenReference

namespace Quic.Vlen.Registered

open Quic.Baseline Quic.Put24.Contract

theorem selected_cases (v : Address) :
    selectedWidth v = 1 ∨ selectedWidth v = 2 ∨ selectedWidth v = 4 ∨ selectedWidth v = 8 := by
  unfold selectedWidth
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

theorem selected_reference (m : Machine p) {load : Load p} {s : m.State} (h : m.admitted load s) :
    BitVec.ofNat 64 (selectedWidth (m.value s)) = m.word h := by
  rw [Machine.word, width_cases]
  rfl

private theorem pc_bound (p : Profile) (k : Key) : (pcTrace p k).length ≤ 14 := by
  have w : k.width = 1 ∨ k.width = 2 ∨ k.width = 4 ∨
      (k.width ≠ 1 ∧ k.width ≠ 2 ∧ k.width ≠ 4) := by omega
  simp only [pcTrace, List.length_map]
  rcases w with h | h | h | ⟨h1, h2, h4⟩
  · rw [h]; cases p <;> decide
  · rw [h]; cases p <;> decide
  · rw [h]; cases p <;> decide
  · cases p <;> simp [sites, h1, h2, h4]

theorem footprint_from_extent (p : Profile) (k : Key)
    (text : (Region.mk k.entry (textSize p)).Valid)
    (width : k.width = 1 ∨ k.width = 2 ∨ k.width = 4 ∨ k.width = 8) :
    Footprint p k := by
  constructor
  · intro e he
    obtain ⟨⟨offset, size⟩, site, rfl⟩ := List.mem_map.mp he
    have all : (((sites p k.width).flatMap (granules p)).all fun (o, n) =>
        decide (0 < n ∧ o + n ≤ textSize p)) = true := by
      rcases width with h | h | h | h <;> rw [h] <;> cases p <;> decide
    have fits := of_decide_eq_true (List.all_eq_true.mp all _ site)
    exact offset_fits k.entry (textSize p) offset size text fits.2 fits.1
  · intro e he
    simp only [dataAccesses, List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at he
      next h =>
        cases List.mem_singleton.mp he
        exact Or.inr ⟨Nat.le_refl _, by rw [h]; exact Nat.le_refl _⟩
      next => simp at he

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, (h : m.admitted load s) →
      ∃ t, m.fetched load s (pcTrace p (m.publicKey load s)) t ∧
        m.Output h t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b → a = b)
    (observed : m.Trace)
    (selected : ∀ load s, (m.publicKey load s).width = selectedWidth (m.value s))
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  have run : m.All (fun load s h t => m.Output h t ∧ m.returned load s t ∧ m.status t = some 0) := by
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
      exact pc_bound p _
  · exact ⟨observed, fun _ _ _ same => ⟨congrArg _ same, congrArg _ same, congrArg _ same⟩⟩
  · intro load s events t h actual
    obtain ⟨out, _, status⟩ := run load s events t h actual
    rw [selected load s]
    exact ⟨status, out, selected_reference m h⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e event
    simp only [dataAccesses, List.cons_append, List.nil_append, List.mem_cons] at event
    rcases event with rfl | rfl | event
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split at event
      · cases List.mem_singleton.mp event
        exact Or.inl rfl
      · simp at event

end Quic.Vlen.Registered
