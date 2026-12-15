import Proofs.QuicPersistentCongestionBaseline
import Proofs.QuicPersistentCongestionARM64Execution

namespace Quic.PersistentCongestion.Linked

open Quic.Put24.Contract (Profile)

private theorem arm (p : Profile) : ARMExpected p := by
  intro load s history entry linked link summary
  obtain ⟨t, trace, fetched, mem, ret, bound⟩ := ARM64.executes load.actualEntry s entry
  refine ⟨call_target p load linked.2.2.1, t, trace, fetched, ret, ret.1.trans link, bound, ?_⟩
  have agrees := collapses_iff _ _ _ summary
  by_cases event : (ARM64.before s).establishes history
  · simpa only [if_pos event, ARM64.referenceMemory, if_pos (agrees.mpr event)] using mem
  · simpa only [if_neg event, ARM64.referenceMemory, if_neg (fun h => event (agrees.mp h))] using mem

theorem linux_arm : ARMExpected .linuxArm := arm _
theorem windows_arm : ARMExpected .windowsArm := arm _
theorem macos_arm : ARMExpected .macosArm := arm _

end Quic.PersistentCongestion.Linked

namespace Quic.PersistentCongestion.Baseline

open Quic.Put24.Contract (Profile)

theorem arm_deterministic : ARMDeterminism := by
  intro base s a b t u first second len
  induction first generalizing b u with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at len
  | next running instr rest ih =>
    cases second with
    | done => simp at len
    | @next nextState last other otherTrace _ otherInstr otherRest =>
      have same := Option.some.inj (instr.symm.trans otherInstr)
      subst other
      obtain ⟨sequence, final⟩ := ih _ _ otherRest (Nat.succ.inj len)
      exact ⟨congrArg (List.cons _) sequence,final⟩

private theorem arm_capacity : ARMCapacity := by
  intro base s h
  exact ⟨⟨h.code,h.state,h.span,(fun h => nomatch h)⟩, h.separateCode,h.separateSpan,fun h => nomatch h⟩

private theorem arm_result : ARMResult := by
  intro base s t entry run
  obtain ⟨u,canonical,mem,abi,_⟩ := ARM64.observes base s entry
  rw [(arm_deterministic base s _ _ t u run canonical rfl).2]
  exact ⟨mem,abi⟩

private theorem arm_rollback : ARMRollback := by
  intro base s t entry run noCommit
  simpa only [ARM64.referenceMemory, if_neg noCommit] using (arm_result base s t entry run).1

private theorem arm_effects : ARMEffects := by
  intro instr present
  simp only [ARM64.instructions, List.mem_cons, List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem arm_registered (p : Profile) (linked : Linked.ARMExpected p) :
    Quic.Baseline.Equal (requirements (armClaims p)) :=
  registered (armClaims p) arm_result arm_capacity arm_rollback ARM64.byte_frame ARM64.observes
    arm_deterministic arm_effects linked

theorem linux_arm_equal : LinuxARMExpected := arm_registered _ Linked.linux_arm
theorem windows_arm_equal : WindowsARMExpected := arm_registered _ Linked.windows_arm
theorem macos_arm_equal : MacosARMExpected := arm_registered _ Linked.macos_arm

end Quic.PersistentCongestion.Baseline
