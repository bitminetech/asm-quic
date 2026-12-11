import Expected.QuicBytesIsBaseline
import Proofs.QuicEqualBaseline

namespace Quic.BytesIs.Registered

open Quic.Baseline
open Quic.Put24.Contract hiding Event
open Quic.Equal.Registered (Event InsideAccess region timing)

theorem completed {p} (m : Machine p)
    (status : Results m fun _ _ _ t => m.status t = 0)
    (result : Result m) (safe : Safe m) (held : Held m)
    (frame : Results m fun load s _ t => m.frame load s t ∧ m.abi load s t)
    (finite : Finite m) (paired : Paired m Eq)
    (disclosure : Results m fun load s _ t => m.disclosure load s t)
    (effects : NoInteraction m) (transferred : Results m m.transferred) : Equal (requirements m) := by
  have loading : LoadPreserved p := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s _ t => m.status t ≠ 0 → m.bytes s = m.bytes t := by
    intro l s tr t h observed failure
    exact False.elim (failure (status l s tr t h observed))
  have publicTiming : ∀ cost, Paired m (fun a b => timing cost a = timing cost b) := by
    intro cost l s tr t l' s' tr' t' h h' ran ran' key
    exact congrArg (timing cost) (paired l s tr t l' s' tr' t' h h' ran ran' key)
  exact ⟨status, status, result, result, rollback, rollback, ⟨safe, held⟩,
    ⟨⟨safe, held⟩, effects⟩, ⟨finite, effects⟩, effects, effects, effects, effects, transferred,
    ⟨loading, frame⟩, ⟨⟨safe, held⟩, effects⟩, effects, finite, ⟨finite, effects⟩,
    disclosure, paired, paired, publicTiming, disclosure, publicTiming, effects, ⟨rollback, effects⟩,
    effects, effects⟩

theorem safeCallee {p k e}
    (same : k.count = k.extent) (positive : 0 < e.fetch)
    (h : Quic.Equal.Registered.SafeEvent p k.calleeKey e) : SafeEvent p k e := by
  refine ⟨positive, Or.inr h.1, ?_, h.2.2.1⟩
  intro a w read
  obtain ⟨r, mem, inside⟩ := h.2.1 a w read
  refine ⟨r, ?_, inside⟩
  simp [Quic.Equal.Registered.dataReads, Public.calleeKey, same] at mem
  simp [inputs, same]
  rcases mem with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- A completed deterministic run stops at its first continuation. -/
inductive Chain {State : Type} (step : State → Option (Event × State)) :
    State → List Event → State → Prop where
  | stop (s : State) : Chain step s [] s
  | next {s t u e es} (one : step s = some (e,t)) (later : Chain step t es u) :
      Chain step s (e :: es) u

theorem Chain.append {State} {step : State → Option (Event × State)}
    {s t u a b} (first : Chain step s a t) (second : Chain step t b u) :
    Chain step s (a ++ b) u := by
  induction first with
  | stop => exact second
  | next one _ ih => exact .next one (ih second)

theorem Chain.completedUnique {State} {step : State → Option (Event × State)}
    (pc : State → Address) (atEvent : ∀ s e t, step s = some (e,t) → e.pc = pc s)
    {s t u a b resume} (first : Chain step s a t) (second : Chain step s b u)
    (ret : pc t = resume) (ret' : pc u = resume)
    (apart : ∀ e ∈ a, e.pc ≠ resume) (apart' : ∀ e ∈ b, e.pc ≠ resume) : a = b ∧ t = u := by
  induction first generalizing b u with
  | stop s =>
    cases second with
    | stop => exact ⟨rfl, rfl⟩
    | next one _ => exact (apart' _ (by simp) ((atEvent _ _ _ one).trans ret)).elim
  | next one _ ih =>
    cases second with
    | stop => exact (apart _ (by simp) ((atEvent _ _ _ one).trans ret')).elim
    | next two later =>
      cases Option.some.inj (one.symm.trans two)
      obtain ⟨rfl, rfl⟩ := ih later ret ret'
        (fun e h => apart e (List.mem_cons_of_mem _ h))
        (fun e h => apart' e (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

theorem SafeEvent.noResume {p k e external} (lease : Leases p k external)
    (safe : SafeEvent p k e) : e.pc ≠ k.resume := by
  intro atResume
  rcases safe.2.1 with ⟨lo, hi⟩ | ⟨lo, hi⟩
  · apply lease.callerOutside.1
    rw [← atResume]
    exact ⟨lo, by have := safe.1; omega⟩
  · apply lease.callerOutside.2
    rw [← atResume]
    exact ⟨lo, by have := safe.1; omega⟩

end Quic.BytesIs.Registered
