import Proofs.QuicPersistentCongestionBaseline
import Proofs.QuicPersistentCongestionRISCV64Execution

namespace Quic.PersistentCongestion.Linked

open Quic.Put24.Contract (Profile)

theorem linux_rv : LinuxRVExpected := by
  intro load e history base linked ra summary
  obtain ⟨t, trace, fetched, mem, ret, bound⟩ := RISCV64.executes e
  refine ⟨call_target .linuxRV load linked.2.2.1, t, trace, fetched, ret, ret.1.trans (congrArg some ra), bound, ?_⟩
  have agrees := collapses_iff _ _ _ summary
  by_cases event : (RISCV64.before e).establishes history
  · simpa only [if_pos event, RISCV64.referenceMemory, if_pos (agrees.mpr event)] using mem
  · simpa only [if_neg event, RISCV64.referenceMemory, if_neg (fun h => event (agrees.mp h))] using mem

end Quic.PersistentCongestion.Linked

namespace Quic.PersistentCongestion.Baseline

open Quic.Put24.Contract (Profile)
open Quic.RISCV64.WordRAM Quic.RISCV64.LinuxRAM

theorem rv_deterministic : RVDeterminism := by
  intro base s a b t u first second len
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at len
  | next event step rest ih =>
    cases second with
    | done => simp at len
    | @next _ otherState _ other _ otherEvent otherStep otherRest =>
      have sameEvent := Option.some.inj (event.symm.trans otherEvent)
      have sameState := (EStateM.Result.ok.inj (step.symm.trans otherStep)).2
      subst other
      subst otherState
      obtain ⟨sequence, final⟩ := ih _ _ otherRest (Nat.succ.inj len)
      exact ⟨congrArg (List.cons _) sequence,final⟩

private theorem rv_capacity : RVCapacity := by
  intro e
  exact ⟨⟨e.codeExtent,e.stateExtent,e.spanExtent,(fun h => nomatch h)⟩, e.separateCode,e.separateSpan,fun h => nomatch h⟩

private theorem rv_frame : RVFrame := by
  intro e t memory addr unaffected
  rw [memory, RISCV64.referenceMemory]
  split
  · rw [patchWord_outside _ _ _ _ (fun i hi equal => ?_),
      patchWord_outside _ _ _ _ (fun i hi equal => ?_),
      patchWord_outside _ _ _ _ (fun i hi equal => ?_)]
    all_goals
      first
      | exact unaffected 0x8d8 (by simp [RISCV64.WriteField]) ⟨i,hi,BitVec.eq_of_toNat_eq equal⟩
      | exact unaffected 0x8c8 (by simp [RISCV64.WriteField]) ⟨i,hi,BitVec.eq_of_toNat_eq equal⟩
      | exact unaffected 0x8b8 (by simp [RISCV64.WriteField]) ⟨i,hi,BitVec.eq_of_toNat_eq equal⟩
  · rfl

private theorem rv_result : RVResult := by
  intro e t run
  obtain ⟨u,canonical,mem,abi,_⟩ := RISCV64.observes e
  rw [(rv_deterministic e.base e.initial _ _ t u run canonical rfl).2]
  exact ⟨mem,abi⟩

private theorem rv_rollback : RVRollback := by
  intro e t run noCommit
  simpa only [RISCV64.referenceMemory, if_neg noCommit] using (rv_result e t run).1

private theorem rv_effects : RVEffects := by
  intro row present
  simp only [RISCV64.instructions, List.mem_cons, List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem linux_rv_equal : LinuxRVExpected :=
  registered rvClaims rv_result rv_capacity rv_rollback rv_frame RISCV64.observes
    rv_deterministic rv_effects Linked.linux_rv

end Quic.PersistentCongestion.Baseline
