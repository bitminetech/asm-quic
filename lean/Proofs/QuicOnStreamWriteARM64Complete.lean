import Proofs.QuicOnStreamWriteARM64Body
import Proofs.QuicOnStreamWriteARM64Engine

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


attribute [local irreducible] readLE Input.count Input.Result Input.offset prefixLog finalLog
  placed fuel endingBound cost ending

theorem total (e : Loaded load a) :
    ∃ t log, Completed (machine os) a t log ∧ plan a log := by
  obtain ⟨s,es,first,lookup,c,pc,slot,active⟩ := prepare e
  obtain ⟨u,tail,out,path,last,bound,res,held,next⟩ := conclude e c pc slot active
  obtain ⟨t,run,done⟩ := finish e held next
  have whole := (first.append path).append (.block run (final_scope e))
  refine ⟨t,_,⟨whole,congrArg some done.pc,⟨done.status,out,res,?_⟩,
    done.frame.outside,done.abi,?_⟩,es,tail,lookup,last,rfl⟩
  · change ∀ j < a.x.extent, view (bytes t.mem) a.b.state j = out j
    rw [← e.input.extent]
    exact done.view.arena e.geometry
  · change cost ((prefixLog a.b a.x es ++ tail) ++ (finalLog a.b).map Observation.step) ≤ fuel a.x
    have initial := prefix_bound lookup
    have final := final_bound a
    rw [cost_append,cost_append,fuel]
    unfold endingBound at bound
    omega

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

end Quic.OnStreamWrite.ARM64
