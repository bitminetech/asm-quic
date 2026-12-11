import Proofs.QuicRefStreamLayout
import Expected.QuicRefStreamContract
import Proofs.QuicPut24Contract

namespace Quic.RefStream.Registered

open Quic.Baseline Quic.Put24.Contract

set_option linter.unusedSimpArgs false

theorem boundedTrace (p : Profile) (k : Public) : (trace p k).length ≤ 21 := by
  cases p <;> cases h : k.path <;> simp [trace, x86, h]

theorem dataKind (step : TraceEvent) (e : Event) (h : e ∈ datums step) :
    e.kind = .read ∨ e.kind = .write := by
  simp only [datums, List.mem_append, List.mem_map] at h
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b → a = b ∧ left = right)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s) (m.stateSize s)) :
    Equal m.Requirements := by
  have observed : m.Trace := by
    intro load s events t h actual
    obtain ⟨result, fetched, _⟩ := replay load s h
    exact (unique load s _ _ t result actual fetched).2
  have run : m.All (fun load s t => m.Output s t ∧ m.returned load s t ∧ m.status t = some 0) := by
    intro load s events t h actual
    obtain ⟨result, fetched, spec⟩ := replay load s h
    cases (unique load s _ _ t result actual fetched).1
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
      exact ⟨boundedTrace _ _, rfl⟩
  · exact ⟨observed, fun _ _ _ same => congrArg _ same⟩
  · intro load s events t h actual
    obtain ⟨out, _, status⟩ := run load s events t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · exact fun _ _ _ _ _ _ step _ e seen => dataKind step e seen

end Quic.RefStream.Registered
