import Proofs.QuicStreamNewARM64ConnIndexPath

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

def connRecords (a : Invocation os) (s : State) :=
  Quic.ConnIndex.Registered.trace .linuxArm
    ⟨a.calls.conn.actualEntry,(Quic.ConnIndex.ARM64.tablePtr s),(Quic.ConnIndex.ARM64.indexPtr s),
      (Quic.ConnIndex.ARM64.outputPtr s),s.sp,(a.calls.conn.actualCall + 4)⟩

theorem conn_tail (a : Invocation os) (s : State) :
    ∀ event ∈ (connRecords a s).tail, event.1 ≠ a.calls.conn.actualEntry := by
  simp [connRecords,Quic.ConnIndex.Registered.trace]

theorem conn_certified (h : connEntry os a s)
    (ptrOut : (Quic.ConnIndex.ARM64.outputPtr s) = outputCell (buffers a)) :
    ∃ t, Quic.ConnIndex.ARM64.Recorded a.calls.conn.actualEntry s (connRecords a s) t ∧
      Looked a s t (a.calls.conn.actualCall + 4) (Quic.ConnIndex.ARM64.input s).word := by
  cases os
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnIndex.ARM64.replayAt .linux _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnIndex.ARM64.replayAt .windows _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnIndex.ARM64.replayAt .macos _ s h
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

def connLog (p : Buffers) : List Event :=
  [⟨p.connEntry + 0, 4, [(.read, inputCell p, 8)]⟩,
   ⟨p.connEntry + 4, 4, [(.read, p.state + 912, 8)]⟩,
   ⟨p.connEntry + 8, 4, []⟩,
   ⟨p.connEntry + 12, 4, []⟩,
   ⟨p.connEntry + 16, 4, []⟩,
   ⟨p.connEntry + 20, 4, []⟩,
   ⟨p.connEntry + 24, 4, []⟩,
   ⟨p.connEntry + 28, 4, [(.write, outputCell p, 8)]⟩,
   ⟨p.connEntry + 32, 4, []⟩,
   ⟨p.connEntry + 36, 4, []⟩]

theorem conn_run (e : Loaded load a)
    (r : LookupReady a s a.calls.conn.actualEntry (a.calls.conn.actualCall + 4)
      (ptr (buffers a) 912) (inputCell (buffers a))
      (Quic.StreamFree.word Quic.ConnAt.tableOffset) (Quic.StreamFree.word a.input.layout.base.conn)) :
    ∃ t, Runs a (connLog (buffers a)) s t ∧ Looked a s t (a.calls.conn.actualCall + 4)
      (Quic.StreamFree.word a.input.layout.owner) := by
  have entry := conn_entry e r
  obtain ⟨t,steps,result⟩ := conn_certified entry r.arg2
  have path := conn_steps e steps (fun _ _ _ _ _ => entry) (conn_tail a s)
  have p0 : (Quic.ConnIndex.ARM64.tablePtr s) = (ptr (buffers a) 912) := r.arg0
  have p1 : (Quic.ConnIndex.ARM64.indexPtr s) = (inputCell (buffers a)) := r.arg1
  have p2 : (Quic.ConnIndex.ARM64.outputPtr s) = outputCell (buffers a) := r.arg2
  have value : (Quic.ConnIndex.ARM64.input s).word = (Quic.StreamFree.word a.input.layout.owner) := by
    unfold Quic.ConnIndex.Registered.Input.word Quic.ConnIndex.ARM64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact Resources.ownerIndex (p := buffers a) a.input e.geometry
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold connRecords at path
  rw [p0,p1,p2,r.sp] at path
  exact path

end Quic.StreamNew.ARM64
