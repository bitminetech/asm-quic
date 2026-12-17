import Proofs.QuicStreamFreeARM64ConnAtPath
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

def connRecords (a : Invocation os) (s : State) :=
  Quic.ConnAt.Registered.trace .linuxArm
    ⟨a.calls.conn.actualEntry,(Quic.ConnAt.ARM64.tablePtr s),(Quic.ConnAt.ARM64.indexPtr s),
      (Quic.ConnAt.ARM64.outputPtr s),s.sp,(a.calls.conn.actualCall + 4)⟩

theorem conn_tail (a : Invocation os) (s : State) :
    ∀ event ∈ (connRecords a s).tail, event.1 ≠ a.calls.conn.actualEntry := by
  simp [connRecords,Quic.ConnAt.Registered.trace]

theorem conn_certified (h : connEntry os a s)
    (ptrOut : (Quic.ConnAt.ARM64.outputPtr s) = outputCell (buffers a)) :
    ∃ t, Quic.ConnAt.ARM64.Recorded a.calls.conn.actualEntry s (connRecords a s) t ∧
      Looked a s t (a.calls.conn.actualCall + 4) (Quic.ConnAt.ARM64.input s).word := by
  cases os
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnAt.ARM64.replayAt .linux _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnAt.ARM64.replayAt .windows _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnAt.ARM64.replayAt .macos _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

theorem conn_run (e : Loaded load a)
    (r : LookupReady a s a.calls.conn.actualEntry (a.calls.conn.actualCall + 4)
      (ptr (buffers a) 912) (ptr (buffers a) (a.input.layout.stream + 8))
      (Quic.StreamFree.word ConnAt.tableOffset) (Quic.StreamFree.word a.input.layout.owner)) :
    ∃ t, Runs a (connLog (buffers a) a.input.layout) s t ∧ Looked a s t (a.calls.conn.actualCall + 4)
      (Quic.StreamFree.word a.input.layout.conn) := by
  have entry := conn_entry e r
  obtain ⟨t,steps,result⟩ := conn_certified entry r.arg2
  have path := conn_steps e steps (fun _ _ _ _ _ => entry) (conn_tail a s)
  have p0 : (Quic.ConnAt.ARM64.tablePtr s) = (ptr (buffers a) 912) := r.arg0
  have p1 : (Quic.ConnAt.ARM64.indexPtr s) = (ptr (buffers a) (a.input.layout.stream + 8)) := r.arg1
  have p2 : (Quic.ConnAt.ARM64.outputPtr s) = outputCell (buffers a) := r.arg2
  have value : (Quic.ConnAt.ARM64.input s).word = (Quic.StreamFree.word a.input.layout.conn) := by
    unfold Quic.ConnAt.Registered.Input.word Quic.ConnAt.ARM64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact (a.input.arena e.geometry).connection_result
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold connRecords at path
  rw [p0,p1,p2,r.sp] at path
  have owner : ptr (buffers a) (a.input.layout.stream + 8) =
      stateAt (buffers a) a.input.layout.stream + 8 := by
    unfold ptr stateAt
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [owner] at path
  exact path

end Quic.StreamFree.ARM64
