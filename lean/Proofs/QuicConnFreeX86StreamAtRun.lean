import Proofs.QuicConnFreeX86StreamAtPath
import Proofs.QuicConnFreeX86Return
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def slotRecords (a : Invocation os) (s : Cpu) :=
  Quic.StreamAt.Registered.trace .linuxX86
    ⟨a.calls.slot.actualEntry,s.regs.rdi,s.regs.rsi,
      s.regs.rdx,s.regs.rsp,(a.calls.slot.actualCall + 5)⟩

theorem slot_tail (a : Invocation os) (s : Cpu) :
    ∀ event ∈ (slotRecords a s).tail, event.1 ≠ a.calls.slot.actualEntry := by
  simp [slotRecords,Quic.StreamAt.Registered.trace]

theorem slot_certified (h : slotEntry os a s)
    (ptrOut : s.regs.rdx = outputCell (buffers a)) :
    ∃ t, Quic.StreamAt.X86_64.Recorded a.calls.slot.actualEntry s (slotRecords a s) t ∧
      Looked a s t (a.calls.slot.actualCall + 5) (Quic.StreamAt.X86_64.input s).word := by
  cases os
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamAt.X86_64.replayAt .linux _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamAt.X86_64.replayAt .windows _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.StreamAt.X86_64.replayAt .macos _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

theorem slot_run (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.streams)
    (r : LookupReady a s a.calls.slot.actualEntry (a.calls.slot.actualCall + 5)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word i)) :
    ∃ t, Runs a (slotLog (buffers a)) s t ∧ Looked a s t (a.calls.slot.actualCall + 5)
      (Quic.StreamFree.word (a.input.layout.base.slot i)) := by
  have entry := slot_entry e ok r
  obtain ⟨t,steps,result⟩ := slot_certified entry r.arg2
  have path := slot_steps e steps (fun _ _ _ _ _ => Or.inl entry) (slot_tail a s)
  have p0 : s.regs.rdi = (ptr (buffers a) 928) := r.arg0
  have p1 : s.regs.rsi = (inputCell (buffers a)) := r.arg1
  have p2 : s.regs.rdx = outputCell (buffers a) := r.arg2
  have value : (Quic.StreamAt.X86_64.input s).word = (Quic.StreamFree.word (a.input.layout.base.slot i)) := by
    unfold Quic.StreamAt.Registered.Input.word Quic.StreamAt.X86_64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact (a.input.arena e.geometry).lookup_result ok
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold slotRecords at path
  rw [p0,p1,p2,r.sp] at path
  simp only [Quic.StreamAt.Registered.trace,List.map_cons,List.map_nil,slotEvent] at path
  have offset (d : Nat) (hd : d < 24) :
      (a.calls.slot.actualEntry + BitVec.ofNat 64 d - a.calls.slot.actualEntry).toNat = d :=
    site_offset (by omega)
  simp only [offset 0 (by decide),offset 3 (by decide),offset 7 (by decide),offset 11 (by decide),offset 15 (by decide),offset 18 (by decide),offset 21 (by decide),offset 23 (by decide)] at path
  exact path

end Quic.ConnFree.X86_64
