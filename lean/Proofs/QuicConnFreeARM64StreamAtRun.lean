import Proofs.QuicConnFreeARM64StreamAtPath
import Proofs.QuicConnFreeARM64Return
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def slotRecords (a : Invocation os) (s : State) :=
  Quic.StreamAt.Registered.trace .linuxArm
    ⟨a.calls.slot.actualEntry,(Quic.StreamAt.ARM64.tablePtr s),(Quic.StreamAt.ARM64.indexPtr s),
      (Quic.StreamAt.ARM64.outputPtr s),s.sp,(a.calls.slot.actualCall + 4)⟩

theorem slot_tail (a : Invocation os) (s : State) :
    ∀ event ∈ (slotRecords a s).tail, event.1 ≠ a.calls.slot.actualEntry := by
  simp [slotRecords,Quic.StreamAt.Registered.trace]

theorem slot_certified (h : slotEntry os a s)
    (ptrOut : (Quic.StreamAt.ARM64.outputPtr s) = outputCell (buffers a)) :
    ∃ t, Quic.StreamAt.ARM64.Recorded a.calls.slot.actualEntry s (slotRecords a s) t ∧
      Looked a s t (a.calls.slot.actualCall + 4) (Quic.StreamAt.ARM64.input s).word := by
  cases os
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamAt.ARM64.replayAt .linux _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamAt.ARM64.replayAt .windows _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamAt.ARM64.replayAt .macos _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

theorem slot_run (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.streams)
    (r : LookupReady a s a.calls.slot.actualEntry (a.calls.slot.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word i)) :
    ∃ t, Runs a (slotLog (buffers a)) s t ∧ Looked a s t (a.calls.slot.actualCall + 4)
      (Quic.StreamFree.word (a.input.layout.base.slot i)) := by
  have entry := slot_entry e ok r
  obtain ⟨t,steps,result⟩ := slot_certified entry r.arg2
  have path := slot_steps e steps (fun _ _ _ _ _ => Or.inl entry) (slot_tail a s)
  have p0 : (Quic.StreamAt.ARM64.tablePtr s) = (ptr (buffers a) 928) := r.arg0
  have p1 : (Quic.StreamAt.ARM64.indexPtr s) = (inputCell (buffers a)) := r.arg1
  have p2 : (Quic.StreamAt.ARM64.outputPtr s) = outputCell (buffers a) := r.arg2
  have value : (Quic.StreamAt.ARM64.input s).word = (Quic.StreamFree.word (a.input.layout.base.slot i)) := by
    unfold Quic.StreamAt.Registered.Input.word Quic.StreamAt.ARM64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact (a.input.arena e.geometry).lookup_result ok
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold slotRecords at path
  rw [p0,p1,p2,r.sp] at path
  exact path

end Quic.ConnFree.ARM64
