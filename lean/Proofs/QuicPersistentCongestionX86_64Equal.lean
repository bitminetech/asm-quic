import Proofs.QuicPersistentCongestionBaseline
import Proofs.QuicPersistentCongestionX86_64

namespace Quic.PersistentCongestion.Linked

open Quic.Put24.Contract (Profile)

private theorem x86 (p : Profile) : X86Expected p := by
  intro load s history entry linked retSlot summary
  obtain ⟨t, trace, fetched, mem, ret, bound⟩ := X86_64.executes load.actualEntry s entry
  refine ⟨call_target p load linked.2.2.1, t, trace, fetched, ret, ret.1.trans retSlot, bound, ?_⟩
  have agrees := collapses_iff _ _ _ summary
  by_cases event : (X86_64.before s).establishes history
  · simpa only [if_pos event, X86_64.referenceMemory, if_pos (agrees.mpr event)] using mem
  · simpa only [if_neg event, X86_64.referenceMemory, if_neg (fun h => event (agrees.mp h))] using mem

theorem linux_x86 : X86Expected .linuxX86 := x86 _
theorem windows_x86 : X86Expected .windowsX86 := x86 _
theorem macos_x86 : X86Expected .macosX86 := x86 _

end Quic.PersistentCongestion.Linked

namespace Quic.PersistentCongestion.Baseline

open Quic.Put24.Contract (Profile)

theorem x86_deterministic : X86Determinism := by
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

private theorem x86_capacity : X86Capacity := by
  intro base s h
  exact ⟨⟨h.code,h.state,h.span,fun _ => h.retSlot⟩,
    h.separateCode,h.separateSpan,fun _ => h.separateRet⟩

private theorem x86_result : X86Result := by
  intro base s t entry run
  obtain ⟨u,canonical,mem,abi,_⟩ := X86_64.observes base s entry
  rw [(x86_deterministic base s _ _ t u run canonical rfl).2]
  exact ⟨mem,abi⟩

private theorem x86_rollback : X86Rollback := by
  intro base s t entry run noCommit
  simpa only [X86_64.referenceMemory, if_neg noCommit] using (x86_result base s t entry run).1

private theorem x86_effects : X86Effects := by
  intro off present
  change off ∈ [0,7,10,14,16,20,26,28,33,40,42,49,51,54,57,59,62,64,67,69,76,87,98,105,107] at present
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,trivial⟩

private theorem x86_registered (p : Profile) (linked : Linked.X86Expected p) :
    Quic.Baseline.Equal (requirements (x86Claims p)) :=
  registered (x86Claims p) x86_result x86_capacity x86_rollback X86_64.byte_frame X86_64.observes
    x86_deterministic x86_effects linked

theorem linux_x86_equal : LinuxX86Expected := x86_registered _ Linked.linux_x86
theorem windows_x86_equal : WindowsX86Expected := x86_registered _ Linked.windows_x86
theorem macos_x86_equal : MacosX86Expected := x86_registered _ Linked.macos_x86

end Quic.PersistentCongestion.Baseline
