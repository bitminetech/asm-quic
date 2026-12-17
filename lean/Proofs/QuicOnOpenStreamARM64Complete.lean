import Proofs.QuicOnOpenStreamARM64Cost
import Proofs.QuicOnOpenStreamARM64Engine

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem conclude (e : Loaded load a) (d : Decision a s) :
    ∃ t, Route engine os.profile a.b (children a) (ending a.b a.x os) s t ∧
      cost (ending a.b a.x os) ≤ 46 + AssignIDs.workBound a.x.streams ∧ Finishing a t := by
  rcases d with ⟨no,c,pc⟩ | ⟨pc,c,word,i,h⟩
  · obtain ⟨t,route,bound,next⟩ := notify e no c pc
    have limit := notification_bound (a := a) bound
    simp only [ending,no,e.input.capacity]
    rcases next with ⟨short,fin⟩ | k
    · rw [if_neg short,List.append_nil]
      exact ⟨t,route,by omega,fin⟩
    · obtain ⟨r,run,fin⟩ := publish e no k
      rw [if_pos k.room]
      exact ⟨r,route.append (.block run (publish_scope e k.room)),
        by rw [cost_append,cost_steps];omega,fin⟩
  · obtain ⟨t,route,bound,fin⟩ := successful e c pc word h
    simp only [ending,h.opened]
    exact ⟨t,route,success_bound (a := a) (i := i) bound,fin⟩

theorem total (e : Loaded load a) : ∃ t log, Completed (machine os) a t log ∧ plan a log := by
  obtain ⟨s,es,lookup,init,create,d⟩ := prepare e
  obtain ⟨v,route,bound,fin⟩ := conclude e d
  obtain ⟨t,path,done,same⟩ := restore_exit e fin.held fin.pc fin.status
  have whole := (init.append route).append (.block path (return_scope e))
  refine ⟨t,_,⟨whole,congrArg some done.pc,⟨done.status,?_,?_⟩,done.frame.outside,
    done.abi,complete_bound lookup create bound⟩,es,lookup,rfl⟩
  · change a.x.ArenaAfter (view (bytes t.mem) a.b.state)
    rw [same]
    exact fin.state
  · change Mirror a.x.capacity (view (bytes t.mem) a.b.actions) a.x.actionsAfter
    rw [same]
    exact fin.actions

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) plan deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a h
    exact total h
  · intro l a es l' d fs h k p q eq pub
    exact paired h k p q eq pub

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.OnOpenStream.ARM64
