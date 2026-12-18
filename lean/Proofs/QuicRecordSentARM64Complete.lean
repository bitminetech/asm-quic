import Proofs.QuicRecordSentARM64Plan
import Proofs.QuicRecordSentARM64Engine

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



theorem total (e : Loaded load a) :
    ∃ t log, Completed (machine os) a t log ∧ plan a log := by
  have cov := coverage_checked os
  obtain ⟨s,first,c,pc,flags,bound⟩ := account e cov
  have last : ∃ (es : List (Address × List (Address × Nat) × List (Address × Nat))) (u : State),
      Route engine os.profile a.b (children a) (accountTrace a ++ (if a.x.eliciting then recoveryTrace a es else [])) a.initial u ∧
      Control a (placed a.b (original a) a.x.after) u ∧
      u.pc = (buffers a).entry + BitVec.ofNat 64 232 ∧ (a.x.eliciting → TimerPlan a es) ∧ es.length ≤ 365 := by
    by_cases yes : a.x.eliciting
    · rw [if_pos yes] at pc
      obtain ⟨es,t,path,d,ret,pl,lim⟩ := recover e cov yes c pc flags
      refine ⟨es,t,?_,d,ret,fun _ => pl,lim⟩
      rw [if_pos yes]
      exact first.append path
    · rw [if_neg yes] at pc
      refine ⟨[],s,?_,?_,pc,fun z => (yes z).elim,by decide⟩
      · rw [if_neg yes,List.append_nil]; exact first
      · rw [Input.after,if_neg yes]; exact c
  obtain ⟨es,u,path,ctrl,ret,pl,lim⟩ := last
  obtain ⟨t,run,done⟩ := finish e ctrl ret
  have whole := path.append (.block run (final_scope e))
  refine ⟨t,wholeTrace a es,⟨whole,congrArg some done.pc,⟨done.status,?_⟩,
    done.frame.outside,done.abi,budget a es bound lim⟩,es,pl,rfl⟩
  change ∀ j < a.x.extent, view (bytes t.mem) a.b.state j = a.x.after j
  rw [← e.input.extent]
  exact done.view.arena e.geometry

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) plan deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a h
    exact total h
  · intro l a es l' d fs h k p q eq pub
    exact paired p q eq pub

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.RecordSent.ARM64
