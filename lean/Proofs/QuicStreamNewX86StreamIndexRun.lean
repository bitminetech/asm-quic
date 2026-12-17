import Proofs.QuicStreamNewX86StreamIndexPath

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def indexRecords (a : Invocation os) (s : Cpu) :=
  Quic.StreamIndex.Registered.trace .linuxX86
    ⟨a.calls.index.actualEntry,s.regs.rdi,s.regs.rsi,
      s.regs.rdx,s.regs.rsp,(a.calls.index.actualCall + 5)⟩

theorem index_tail (a : Invocation os) (s : Cpu) :
    ∀ event ∈ (indexRecords a s).tail, event.1 ≠ a.calls.index.actualEntry := by
  simp [indexRecords,Quic.StreamIndex.Registered.trace]

theorem index_certified (h : indexEntry os a s)
    (ptrOut : s.regs.rdx = outputCell (buffers a)) :
    ∃ t, Quic.StreamIndex.X86_64.Recorded a.calls.index.actualEntry s (indexRecords a s) t ∧
      Looked a s t (a.calls.index.actualCall + 5) (Quic.StreamIndex.X86_64.input s).word := by
  cases os
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamIndex.X86_64.replayAt .linux _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamIndex.X86_64.replayAt .windows _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamIndex.X86_64.replayAt .macos _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

def indexLog (p : Buffers) : List Event :=
  [⟨p.indexEntry + 0, 3, [(.read, inputCell p, 8)]⟩,
   ⟨p.indexEntry + 3, 3, [(.read, p.state + 928, 8)]⟩,
   ⟨p.indexEntry + 6, 7, []⟩,
   ⟨p.indexEntry + 13, 4, []⟩,
   ⟨p.indexEntry + 17, 3, [(.write, outputCell p, 8)]⟩,
   ⟨p.indexEntry + 20, 2, []⟩,
   ⟨p.indexEntry + 22, 1, [(.read, p.sp - 112, 8)]⟩]

theorem index_run (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.count)
    (r : LookupReady a s a.calls.index.actualEntry (a.calls.index.actualCall + 5)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word (a.input.layout.base.slot i))) :
    ∃ t, Runs a (indexLog (buffers a)) s t ∧ Looked a s t (a.calls.index.actualCall + 5)
      (Quic.StreamFree.word i) := by
  have entry := index_entry e ok r
  obtain ⟨t,steps,result⟩ := index_certified entry r.arg2
  have path := index_steps e steps (fun _ _ _ _ _ => entry) (index_tail a s)
  have p0 : s.regs.rdi = (ptr (buffers a) 928) := r.arg0
  have p1 : s.regs.rsi = (inputCell (buffers a)) := r.arg1
  have p2 : s.regs.rdx = outputCell (buffers a) := r.arg2
  have value : (Quic.StreamIndex.X86_64.input s).word = (Quic.StreamFree.word i) := by
    unfold Quic.StreamIndex.Registered.Input.word Quic.StreamIndex.X86_64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact Resources.streamIndex (p := buffers a) a.input e.geometry ok
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold indexRecords at path
  rw [p0,p1,p2,r.sp] at path
  simp only [Quic.StreamIndex.Registered.trace,List.map_cons,List.map_nil,indexEvent] at path
  have offset (d : Nat) (hd : d < 23) :
      (a.calls.index.actualEntry + BitVec.ofNat 64 d - a.calls.index.actualEntry).toNat = d :=
    site_offset (by omega)
  simp only [offset 0 (by decide),offset 3 (by decide),offset 6 (by decide),offset 13 (by decide),offset 17 (by decide),offset 20 (by decide),offset 22 (by decide)] at path
  exact path

end Quic.StreamNew.X86_64
