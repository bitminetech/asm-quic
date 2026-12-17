import Proofs.QuicStreamNewX86ConnIndexPath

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

def connRecords (a : Invocation os) (s : Cpu) :=
  Quic.ConnIndex.Registered.trace .linuxX86
    ⟨a.calls.conn.actualEntry,s.regs.rdi,s.regs.rsi,
      s.regs.rdx,s.regs.rsp,(a.calls.conn.actualCall + 5)⟩

theorem conn_tail (a : Invocation os) (s : Cpu) :
    ∀ event ∈ (connRecords a s).tail, event.1 ≠ a.calls.conn.actualEntry := by
  simp [connRecords,Quic.ConnIndex.Registered.trace]

theorem conn_certified (h : connEntry os a s)
    (ptrOut : s.regs.rdx = outputCell (buffers a)) :
    ∃ t, Quic.ConnIndex.X86_64.Recorded a.calls.conn.actualEntry s (connRecords a s) t ∧
      Looked a s t (a.calls.conn.actualCall + 5) (Quic.ConnIndex.X86_64.input s).word := by
  cases os
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnIndex.X86_64.replayAt .linux _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnIndex.X86_64.replayAt .windows _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩
  · obtain ⟨grant,_⟩ := h
    obtain ⟨t,steps,post,⟨pc,sp,live,kept,ambient⟩,_⟩ :=
      Quic.ConnIndex.X86_64.replayAt .macos _ s grant
    exact ⟨t,steps,pc,sp,live,kept,ambient,by rw [← ptrOut]; exact post.1⟩

def connLog (p : Buffers) : List Event :=
  [⟨p.connEntry + 0, 3, [(.read, inputCell p, 8)]⟩,
   ⟨p.connEntry + 3, 3, [(.read, p.state + 912, 8)]⟩,
   ⟨p.connEntry + 6, 7, []⟩,
   ⟨p.connEntry + 13, 4, []⟩,
   ⟨p.connEntry + 17, 3, [(.write, outputCell p, 8)]⟩,
   ⟨p.connEntry + 20, 2, []⟩,
   ⟨p.connEntry + 22, 1, [(.read, p.sp - 112, 8)]⟩]

theorem conn_run (e : Loaded load a)
    (r : LookupReady a s a.calls.conn.actualEntry (a.calls.conn.actualCall + 5)
      (ptr (buffers a) 912) (inputCell (buffers a))
      (Quic.StreamFree.word Quic.ConnAt.tableOffset) (Quic.StreamFree.word a.input.layout.base.conn)) :
    ∃ t, Runs a (connLog (buffers a)) s t ∧ Looked a s t (a.calls.conn.actualCall + 5)
      (Quic.StreamFree.word a.input.layout.owner) := by
  have entry := conn_entry e r
  obtain ⟨t,steps,result⟩ := conn_certified entry r.arg2
  have path := conn_steps e steps (fun _ _ _ _ _ => entry) (conn_tail a s)
  have p0 : s.regs.rdi = (ptr (buffers a) 912) := r.arg0
  have p1 : s.regs.rsi = (inputCell (buffers a)) := r.arg1
  have p2 : s.regs.rdx = outputCell (buffers a) := r.arg2
  have value : (Quic.ConnIndex.X86_64.input s).word = (Quic.StreamFree.word a.input.layout.owner) := by
    unfold Quic.ConnIndex.Registered.Input.word Quic.ConnIndex.X86_64.input
    dsimp only
    rw [p0,p1,r.tableWord,r.indexWord]
    exact Resources.ownerIndex (p := buffers a) a.input e.geometry
  rw [value] at result
  refine ⟨t,?_,result⟩
  unfold connRecords at path
  rw [p0,p1,p2,r.sp] at path
  simp only [Quic.ConnIndex.Registered.trace,List.map_cons,List.map_nil,connEvent] at path
  have offset (d : Nat) (hd : d < 23) :
      (a.calls.conn.actualEntry + BitVec.ofNat 64 d - a.calls.conn.actualEntry).toNat = d :=
    site_offset (by omega)
  simp only [offset 0 (by decide),offset 3 (by decide),offset 6 (by decide),offset 13 (by decide),offset 17 (by decide),offset 20 (by decide),offset 22 (by decide)] at path
  exact path

end Quic.StreamNew.X86_64
