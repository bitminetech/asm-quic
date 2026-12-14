import Expected.QuicMayElicitContract
import Proofs.QuicMayElicitResources
import Proofs.QuicPut24Contract

namespace Quic.MayElicit.Contract

open Quic.Baseline Quic.Put24.Contract Resources

private theorem flatMapRows (p : Profile) (k : Key) (area : Area) (rows : List Row) :
    flatten (rows.map (fun row => some ((row.spans p area).map (Span.event k)))) =
      (rows.flatMap (Row.spans p area)).map (Span.event k) := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [flatten] at ih ⊢; exact ih

theorem flatten_planned (p : Profile) (k : Key) : flatten (planned p k) = events p k := by
  have append (a b : Observations) : flatten (a ++ b) = flatten a ++ flatten b := by
    simp [flatten]
  simp only [planned, append, flatMapRows, events, schedule, List.map_append]

theorem equal_from_execution (m : Machine p)
    (replay : ∀ a, m.Admitted a → m.callee a ∧
      ∃ t, m.run a (planned p (m.publicKey a)) t ∧ m.status t = some 0 ∧
        m.returned a t ∧ m.exactMemory a t (m.result a) ∧
        ∀ i, i < 8 → m.byte a t i = some (((m.result a) >>> (8*i)).setWidth 8))
    (det : ∀ a left right t u, m.Admitted a → m.run a left t → m.run a right u →
      left = right ∧ t = u) : Equal m.Requirements := by
  have all : m.All fun a obs t =>
      obs = planned p (m.publicKey a) ∧ m.status t = some 0 ∧ m.returned a t ∧ m.Output a t := by
    intro a obs t entry path
    obtain ⟨_, u, run, status, ret, mem, bytes⟩ := replay a entry
    obtain ⟨same, rfl⟩ := det a _ _ _ _ entry path run
    refine ⟨same, status, ret, mem, ?_, bytes⟩
    unfold Machine.result decisionWord
    split <;> decide
  have visible : m.Trace := by
    constructor
    · intro a obs t h run
      have same := (all a _ _ h run).1
      exact ⟨same, same ▸ flatten_planned p (m.publicKey a)⟩
    · intro a b left right t u ha hb eq first second
      rw [(all a _ _ ha first).1, (all b _ _ hb second).1, eq]
  have commits : m.All fun a _ t => m.status t = some 0 ∧ m.Output a t := by
    intro a obs t h run
    have facts := all a obs t h run
    exact ⟨facts.2.1, facts.2.2.2⟩
  unfold Machine.Requirements
  apply equal_of_evidence
  · intro a h
    have link := h.2.1
    have call : (coordinates p).gate + callOffset p = (coordinates p).call := by
      cases p <;> decide
    constructor
    · rw [link.entry, (m.load a).callIdentity, link.linkedCall, ← call]
      bv_omega
    · rw [link.ring]
      exact direct_target_after_slide p _
  · exact fun a _ _ h run => (commits a _ _ h run).1
  · intro a obs t h run
    rw [(commits a _ _ h run).1]
    decide
  · exact fun a _ _ h run => (commits a _ _ h run).2
  · intro a b left right t u ha hb eq first second i hi
    rw [(commits a _ _ ha first).2.2.2 i hi, (commits b _ _ hb second).2.2.2 i hi,
      Machine.result, eq]
    rfl
  · exact fun a _ _ h run bad => (bad (commits a _ _ h run).1).elim
  · exact commits
  · intro a obs t h run
    exact ⟨(visible.1 a _ _ h run).2, h.2.2, (scheduled_bounds p).2.2.2.1 _ _ h.2.2⟩
  · exact fun a _ _ h run => (all a _ _ h run).2.2.1
  · constructor
    · intro a h
      obtain ⟨_, t, run, _⟩ := replay a h
      exact ⟨_, t, run⟩
    · intro a obs t h run
      rw [(all a _ _ h run).1]
      simpa [planned, Nat.add_assoc] using (scheduled_bounds p).1
  · exact visible
  · exact commits
  · intro clock env a b left right t u ha hb eq first second
    rw [visible.2 a b left right t u ha hb eq first second]
  · intro a obs t h run
    refine ⟨(replay a h).1, ?_⟩
    intro e _
    cases e.kind <;> simp

end Quic.MayElicit.Contract
