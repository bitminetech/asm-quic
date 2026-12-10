import Expected.QuicRd8Contract
import Proofs.QuicPut24Contract

namespace Quic.Rd8.Registered
open Quic.Baseline Quic.Put24.Contract

theorem footprint_of_extents (p : Profile) (k : Public)
    (code : (Region.mk k.entry (textSize p)).Valid)
    (_count : (Region.mk k.count 8).Valid)
    (_wire : k.enough = true → (Region.mk k.input 1).Valid)
    (_out : (Region.mk k.output 8).Valid)
    (_stack : p.stack = 8 → (Region.mk k.stack 8).Valid) :
    Footprint p k := by
  constructor
  · intro e he
    cases h : k.enough <;> cases p <;>
      simp [fetches, fetchSites, h] at he <;>
      (rcases he with rfl | rfl | rfl | rfl | he
       all_goals first
       | exact offset_fits _ _ _ _ code (by decide) (by decide)
       | rcases he with rfl | rfl | rfl <;> exact offset_fits _ _ _ _ code (by decide) (by decide)
       | rcases he with rfl | rfl <;> exact offset_fits _ _ _ _ code (by decide) (by decide))
  · intro e he
    cases h : k.enough <;> cases p <;>
      simp [dataAccesses, h, Profile.stack] at he <;>
      (first | subst e | rcases he with rfl | rfl | rfl | rfl) <;>
      first
      | exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
      | exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
      | exact Or.inr (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
      | exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem oneByteFits (base count : Word) (_h : (Region.mk base count.toNat).Valid)
    (_enough : sufficient count) : (Region.mk base 1).Valid := by
  simp only [Region.Valid] at *
  omega

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.memory t = m.ref s ∧ m.returned load s t ∧ m.status t = some (statusWord (m.count s)))
    (unique : ∀ load s events a b, m.fetched load s events a → m.fetched load s events b → a = b)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  have run : m.All (fun load s t =>
      m.memory t = m.ref s ∧ m.returned load s t ∧ m.status t = some (statusWord (m.count s))) := by
    intro load s t h actual
    obtain ⟨result, fetched, resultSpec⟩ := replay load s h
    cases unique load s _ t result actual fetched
    exact resultSpec
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s t h actual => (run load s t h actual).2.2
  · intro load s t h actual
    rw [(run load s t h actual).2.2]
    by_cases enough : sufficient (m.count s) <;> simp [statusWord, reference, status, enough] <;> decide
  · exact fun load s t h actual => (run load s t h actual).1
  · intro load s t h actual v _ decoded
    rw [(run load s t h actual).1]
    unfold Machine.ref writeReference
    rw [decoded]
  · intro load s t h actual failed
    obtain ⟨mem, _, returned⟩ := run load s t h actual
    by_cases enough : sufficient (m.count s)
    · exact (failed (by simpa [statusWord, reference, status, enough] using returned)).elim
    · simpa [Machine.ref, writeReference, decodeField, reference, enough] using mem
  · intro load s t h actual
    obtain ⟨mem, _, returned⟩ := run load s t h actual
    refine ⟨?_, mem⟩
    by_cases enough : sufficient (m.count s) <;>
      simp [returned, statusWord, reference, status, enough] <;> decide
  · exact fun load s _ h _ => bounded load s h
  · exact fun load s t h actual => (run load s t h actual).2.1
  · constructor
    · intro load s h
      obtain ⟨t, fetched, _⟩ := replay load s h
      exact ⟨t, fetched⟩
    · intro load s _ _ _
      generalize m.publicKey load s = k
      cases h : k.enough <;> cases p <;> simp [trace, fetchSites, maxSteps, h]
  · exact fun _ _ _ same => congrArg _ same
  · exact fun load s t h actual =>
      let r := run load s t h actual
      ⟨r.2.2, r.1⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ e event
    generalize m.publicKey load s = k at *
    cases h : k.enough <;> cases p <;> simp [dataAccesses, Profile.stack, h] at event <;>
      (first | subst e | rcases event with rfl | rfl | rfl | rfl) <;> simp

end Quic.Rd8.Registered
