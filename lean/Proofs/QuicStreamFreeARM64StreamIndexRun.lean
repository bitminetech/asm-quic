import Proofs.QuicStreamFreeARM64StreamIndexPath
import Proofs.QuicStreamFreeARM64Return
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def indexRecords (a : Invocation os) (s : State) :=
  Quic.StreamIndex.Registered.trace .linuxArm
    ⟨a.calls.index.actualEntry,(Quic.StreamIndex.ARM64.tablePtr s),(Quic.StreamIndex.ARM64.indexPtr s),
      (Quic.StreamIndex.ARM64.outputPtr s),s.sp,(a.calls.index.actualCall + 4)⟩

theorem index_tail (a : Invocation os) (s : State) :
    ∀ event ∈ (indexRecords a s).tail, event.1 ≠ a.calls.index.actualEntry := by
  simp [indexRecords,Quic.StreamIndex.Registered.trace]

theorem index_certified (h : indexEntry os a s)
    (ptrOut : (Quic.StreamIndex.ARM64.outputPtr s) = outputCell (buffers a)) :
    ∃ t, Quic.StreamIndex.ARM64.Recorded a.calls.index.actualEntry s (indexRecords a s) t ∧
      Looked a s t (a.calls.index.actualCall + 4) (Quic.StreamIndex.ARM64.input s).word := by
  cases os
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamIndex.ARM64.replayAt .linux _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamIndex.ARM64.replayAt .windows _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamIndex.ARM64.replayAt .macos _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

theorem index_run (e : Loaded load a)
    (r : LookupReady a s a.calls.index.actualEntry (a.calls.index.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.table) (Quic.StreamFree.word a.input.layout.stream)) :
    ∃ t, Runs a (indexLog (buffers a)) s t ∧ Looked a s t (a.calls.index.actualCall + 4)
      (Quic.StreamFree.word a.input.layout.index) := by
  have entry := index_entry e r
  obtain ⟨t,steps,result⟩ := index_certified entry r.arg2
  have path := index_steps e steps (fun _ _ _ _ _ => entry) (index_tail a s)
  have p0 : (Quic.StreamIndex.ARM64.tablePtr s) = (ptr (buffers a) 928) := r.arg0
  have p1 : (Quic.StreamIndex.ARM64.indexPtr s) = (inputCell (buffers a)) := r.arg1
  have p2 : (Quic.StreamIndex.ARM64.outputPtr s) = outputCell (buffers a) := r.arg2
  have value : (Quic.StreamIndex.ARM64.input s).word = (Quic.StreamFree.word a.input.layout.index) := by
    unfold Quic.StreamIndex.Registered.Input.word Quic.StreamIndex.ARM64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact (a.input.arena e.geometry).reverse_result a.input.selected
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold indexRecords at path
  rw [p0,p1,p2,r.sp] at path
  exact path

end Quic.StreamFree.ARM64
