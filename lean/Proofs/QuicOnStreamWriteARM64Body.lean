import Proofs.QuicOnStreamWriteARM64Cost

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


open Quic.Slot.Registered (Obs)
attribute [local irreducible] readLE Input.chunk Input.offset Input.flags Input.Ignored Input.Fits
  Input.tail Input.count allocEvents copyEvents allocationLog successLog rejectPath

def endingBound (x : Input) := 1600 + 7 * x.count + 2424 * (x.tx.length + x.rx.length)

theorem conclude (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 (decisionPC a.x))
    (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) (active : ¬ a.x.Ignored → Live a s) :
    ∃ t log out, Route engine os.profile a.b (children a) log s t ∧ ending a log ∧
      cost log ≤ endingBound a.x ∧ a.x.Result out ∧
      Restorable a (placed a.b (original a) out) t ∧
      t.pc = (a.b.entry + 264) := by
  by_cases ig : a.x.Ignored
  · rw [decisionPC,if_pos ig] at pc
    have unchanged : View a.b (bytes s.mem) (placed a.b (original a) a.x.arena) :=
      View.placed_view e.geometry (fun v h => c.view v (.inl h))
        (c.view.transfer e.geometry e.input).state
    refine ⟨s,[],a.x.arena,?_,?_,Nat.zero_le _,?_,{c.restorable with view := unchanged},pc⟩
    · exact Route.block (.nil s) Scoped.empty
    · rw [ending,if_pos ig]
    · rw [Input.Result,if_pos ig]
  have nz : a.x.offset ≠ 0 := fun bad => ig (by unfold Input.Ignored;exact .inl bad)
  have more : 0 < a.x.count := Nat.pos_of_ne_zero fun bad =>
    ig (by unfold Input.Ignored;exact .inr (.inr (.inr bad)))
  rw [decisionPC,if_neg ig,checkPC] at pc
  by_cases fits : a.x.Fits
  · rw [if_pos fits] at pc
    obtain ⟨u,run,bound,live,word,fail,ok⟩ := attempt e c pc (active ig) slot nz
    have before := alloc_bound (a := a) bound
    by_cases empty : a.x.chunk = 0
    · obtain ⟨ctrl,next⟩ := fail empty
      obtain ⟨t,es,out,path,shape,res,done⟩ := reject e ctrl next word nz
      refine ⟨t,_,out,run.append path,?_,?_,?_,done⟩
      · simp only [ending,if_neg ig,if_pos fits,if_pos empty]
        exact ⟨_,rfl,es,shape,rfl⟩
      · have last := reject_bound shape
        rw [cost_append,endingBound];omega
      · rw [Input.Result,if_neg ig,if_neg (fun h => h.2 empty)]
        exact res
    obtain ⟨ctrl,next,value,room⟩ := ok empty
    obtain ⟨t,path,len,ready,atEnd⟩ := append_chunk e ctrl next live value room nz fits more
    refine ⟨t,_,a.x.queued,run.append path,?_,?_,?_,ready.restorable,atEnd⟩
    · simp only [ending,if_neg ig,if_pos fits,if_neg empty]
      exact ⟨_,rfl,rfl⟩
    · have last := queued_bound (a := a) len
      rw [cost_append,endingBound];omega
    · rw [Input.Result,if_neg ig,if_pos (And.intro fits empty)]
  · rw [if_neg fits] at pc
    obtain ⟨t,es,out,path,shape,res,done⟩ := reject e c pc slot nz
    refine ⟨t,_,out,path,?_,?_,?_,done⟩
    · rw [ending,if_neg ig,if_neg fits]
      exact ⟨es,shape,rfl⟩
    · have last := reject_bound shape
      unfold endingBound;omega
    · rw [Input.Result,if_neg ig,if_neg (fun h => fits h.1)]
      exact res

end Quic.OnStreamWrite.ARM64
