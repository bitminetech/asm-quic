import Proofs.QuicAckFrameX86Answer

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

theorem leave (e : Loaded l a) (p154 : At a s 611) (c : Core a s)
    (w : Address) (v : s.regs.rax = w) :
    ∃ t, Runs a (answerLog a.b ++ exitLog a.b) s t ∧
      Done 0 a (written (bytes s.mem) a.b.answer w) t := by
  have out : inside a.b.output a.b.answer 8 := by simp [inside,Buffers.output]
  have fit : a.b.answer.toNat + 8 ≤ 2^64 := e.geometry.output
  let u155 := op49894500 s
  have store : u155.mem = s.mem.writeSize .q a.b.answer w := by
    simp only [u155,op49894500,c.answer,v];rw [show a.b.answer + 0 = a.b.answer from BitVec.add_zero _]
  have f : Framed a u155 := by
    apply p154.frame.extend
    rw [store]
    exact MemoryFrame.word _ _ _ (fun _ hi => e.geometry.write_byte (.inl out) hi)
  have r154 := site154 e p154
  have p155 : At a u155 615 := by
    refine ⟨?_,p154.live,f⟩
    change s.rip + BitVec.ofNat 64 4 = _
    rw [p154.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u156 := op31c0 u155
  have r155 := site155 e p155
  have p156 : At a u156 617 := by
    refine ⟨?_,p155.live,p155.frame⟩
    change u155.rip + BitVec.ofNat 64 2 = _
    rw [p155.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have view : bytes u156.mem = written (bytes s.mem) a.b.answer w := by
    change bytes u155.mem = _
    rw [store,store8_bytes _ _ _ fit]
  have ep : Epilogue a (written (bytes s.mem) a.b.answer w) u156 := by
    refine ⟨p156.frame,view,by rw [view];exact Saved.answer e c.saved w,p156.live,c.ambient,c.r14,c.r15,?_⟩
    rw [frame_eq _ os]
    exact c.sp
  obtain ⟨t,r,h,_⟩ := restore_exit (code := 0) e ep p156.pc rfl
  refine ⟨t,Path.append ?_ r,h⟩
  have run := r154.append (r155)
  simp [observe,p154.pc,p155.pc,Ea.addr,Ea.offset,Regs.get,c.answer] at run
  exact run

end Quic.AckFrame.X86_64
