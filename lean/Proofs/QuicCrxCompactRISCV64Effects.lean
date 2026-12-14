import Proofs.QuicCrxCompactRISCV64Run

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


private theorem successBind {α β : Type} {a : SailM α} {k : α → SailM β}
    {m q : RAMMachine} {r : β} (h : (a >>= k : SailM β).run m = .ok r q) :
    ∃ v t, a.run m = .ok v t ∧ (k v).run t = .ok r q := by
  rw [run_bind] at h
  split at h
  · exact ⟨_,_,by assumption,h⟩
  · contradiction

private theorem observeEffects {inst : instruction} {m q : RAMMachine} {o : Observation}
    (h : (observe inst).run m = .ok o q) : o.effects = [] := by
  unfold observe at h
  obtain ⟨pc,a,_,rest⟩ := successBind h
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,_,read⟩ := successBind rest
    simp only [run_bind,run_pure] at read
    cases read
    rfl
  · obtain ⟨_,_,_,write⟩ := successBind rest
    simp only [run_bind,run_pure] at write
    cases write
    rfl
  · simp only [run_bind,run_pure] at rest
    cases rest
    rfl

private theorem effectsOfStep {pc : Word} {s t : Guest} {o : Observation}
    (h : step pc s o t) : o.effects = [] := by
  have exec := h.2.1
  unfold fetchedStep at exec
  obtain ⟨raw,m,_,afterFetch⟩ := successBind exec
  cases raw with
  | none => simp only [run_pure] at afterFetch; cases afterFetch
  | some inst =>
    obtain ⟨event,q,seen,afterObserve⟩ := successBind afterFetch
    obtain ⟨ok,b,_,result⟩ := successBind afterObserve
    cases ok
    · simp at result
    · simp only [if_true,run_pure,EStateM.Result.ok.injEq,Option.some.injEq] at result
      exact result.1 ▸ observeEffects seen

theorem noEffects :
    AllRuns machine (fun _ _ trace _ => trace.flatMap Observation.effects = []) := by
  intro l s trace t entry run
  clear entry
  induction run with
  | nil => rfl
  | next h _ ih => rw [List.flatMap_cons, effectsOfStep h, ih]; rfl

end Quic.CrxCompact.RISCV64
