import Proofs.QuicStreamNewARM64StreamIndexPath

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)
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

def indexLog (p : Buffers) : List Event :=
  [⟨p.indexEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.indexEntry + 4, 4, [(.read, p.state + 928, 8)]⟩,
   ⟨p.indexEntry + 8, 4, []⟩,
   ⟨p.indexEntry + 12, 4, []⟩,
   ⟨p.indexEntry + 16, 4, []⟩,
   ⟨p.indexEntry + 20, 4, []⟩,
   ⟨p.indexEntry + 24, 4, []⟩,
   ⟨p.indexEntry + 28, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.indexEntry + 32, 4, []⟩,
   ⟨p.indexEntry + 36, 4, []⟩]

theorem index_run (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.count)
    (r : LookupReady a s a.calls.index.actualEntry (a.calls.index.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word (a.input.layout.base.slot i))) :
    ∃ t, Runs a (indexLog (buffers a)) s t ∧ Looked a s t (a.calls.index.actualCall + 4)
      (Quic.StreamFree.word i) := by
  have entry := index_entry e ok r
  obtain ⟨t,steps,result⟩ := index_certified entry r.arg2
  have path := index_steps e steps (fun _ _ _ _ _ => entry) (index_tail a s)
  have p0 : (Quic.StreamIndex.ARM64.tablePtr s) = (ptr (buffers a) 928) := r.arg0
  have p1 : (Quic.StreamIndex.ARM64.indexPtr s) = (inputCell (buffers a)) := r.arg1
  have p2 : (Quic.StreamIndex.ARM64.outputPtr s) = outputCell (buffers a) := r.arg2
  have value : (Quic.StreamIndex.ARM64.input s).word = (Quic.StreamFree.word i) := by
    unfold Quic.StreamIndex.Registered.Input.word Quic.StreamIndex.ARM64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact Resources.streamIndex (p := buffers a) a.input e.geometry ok
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold indexRecords at path
  rw [p0,p1,p2,r.sp] at path
  exact path

end Quic.StreamNew.ARM64
