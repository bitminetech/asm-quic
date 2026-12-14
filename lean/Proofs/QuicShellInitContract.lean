import Expected.QuicShellInitContract

namespace Quic.ShellInit.Registered

open Quic.Put24.Contract
open Quic.ShellSockaddr (Address TraceEvent OS Span Within Apart)

variable {p : Profile} {m : Model p}

theorem Model.sound
    (geometry : ∀ l s, m.initial l s →
      Placement l m.image.length (m.key l s) ∧
      Geometry p (m.key l s) m.image.length)
    (plan : ∀ f, PlanSafe p f m.image.length (m.plan f))
    (existence : ∀ l s, m.initial l s → ∃ t,
      m.fetched l s (m.Trace (m.key l s)) t ∧ m.pc t = some (m.key l s).target ∧
      m.result t = some (ShellInit.result (m.key l s).extent) ∧ m.Wrote l s t ∧ m.Preserved l s t ∧ m.abi l s t)
    (unique : ∀ l s es es' t t', m.Complete l s es t →
      m.Complete l s es' t' → es = es' ∧ t = t') :
    Quic.Baseline.Equal m.Requirements := by
  have run (l : Load p) (s : m.Initial) (h : m.initial l s) : ∃ t,
      m.Complete l s (m.Trace (m.key l s)) t ∧
      m.result t = some (ShellInit.result (m.key l s).extent) ∧ m.Wrote l s t ∧ m.Preserved l s t ∧ m.abi l s t := by
    obtain ⟨t, steps, pc, rest⟩ := existence l s h
    refine ⟨t, ⟨steps, pc, ?_⟩, rest⟩
    intro e he eq
    obtain ⟨site, mem, rfl⟩ := List.mem_map.mp he
    have ok := List.all_eq_true.mp (plan _).2.1 site mem
    simp only [Site.safe, Bool.and_eq_true, decide_eq_true_eq] at ok
    have limit := ok.1.2
    have positive := ok.1.1
    apply (geometry l s h).1.separate
    refine ⟨site.offset, by omega, eq.symm.trans ?_⟩
    cases site with
    | mk off width data =>
      cases data with
      | saved w i n => cases w <;> rfl
      | _ => rfl
  have done : m.All fun l s es t => es = m.Trace (m.key l s) ∧
      m.result t = some (ShellInit.result (m.key l s).extent) ∧ m.Wrote l s t ∧ m.Preserved l s t ∧ m.abi l s t := by
    intro l s es t h steps
    obtain ⟨t', complete, facts⟩ := run l s h
    obtain ⟨eq, rfl⟩ := unique l s es _ t t' steps complete
    exact ⟨eq, facts⟩
  have zero : m.Status := fun l s es t h r => (done l s es t h r).2.1
  have full : m.Independent := fun l s es t h r => (done l s es t h r).2.2.1
  have result : m.Output := fun l s es t h r =>
    ⟨full l s es t h r, (done l s es t h r).2.2.2.1⟩
  have capacity : m.Capacity := by
    intro l s es t h r ok
    rw [zero l s es t h r, ShellInit.result, if_neg (Nat.not_lt.mpr ok)]
  have rollback : m.Rollback := by
    intro l s es t h r ne a away
    exact (result l s es t h r).2 a away (fun ok => False.elim (ne (capacity l s es t h r ok)))
  have commit : m.Commit := fun l s es t h r =>
    ⟨(done l s es t h r).1, capacity l s es t h r, full l s es t h r⟩
  have bounds : m.Footprint := fun l s es t h r =>
    ⟨(geometry l s h).1, (geometry l s h).2, plan _, (done l s es t h r).1⟩
  have localRun : m.Interaction := fun l s es t h r =>
    ⟨r.1, (done l s es t h r).1, (result l s es t h r).2⟩
  have bounded : m.Bounded := by
    constructor
    · intro l s h
      obtain ⟨t, steps, _⟩ := run l s h
      exact ⟨_, t, steps⟩
    · intro l s es t h r
      rw [(done l s es t h r).1, Model.Trace, List.length_map]
      exact (plan _).1
  have trace : m.PublicTrace := by
    intro l l' s s' es es' t t' h h' r r' key
    rw [(done l s es t h r).1, (done l' s' es' t' h' r').1, key]
  have timing : m.PublicTiming := by
    intro cost l l' s s' es es' t t' h h' r r' key
    rw [trace l l' s s' es es' t t' h h' r r' key]
  have disclosure : m.Disclosure := ⟨zero, result, localRun⟩
  have loading : LoadPreserved p := by
    intro l
    rw [l.entryIdentity,l.callIdentity,← l.linkedTarget]
    ac_rfl
  exact ⟨zero, capacity, result, full, rollback, commit, bounds, ⟨bounds,localRun⟩,
    ⟨bounded,localRun⟩,localRun,localRun,localRun,localRun,localRun,
    ⟨loading,fun l s es t h r => (done l s es t h r).2.2.2.2⟩,
    ⟨bounds,localRun⟩,localRun,bounded,⟨bounded,localRun⟩,
    disclosure,trace,trace,timing,disclosure,timing,localRun,⟨rollback,localRun⟩,localRun,localRun⟩

end Quic.ShellInit.Registered
