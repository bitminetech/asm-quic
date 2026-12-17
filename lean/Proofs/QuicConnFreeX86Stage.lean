import Proofs.QuicConnFreeX86Held
import Proofs.QuicRxLimitsX86_64Flags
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

variable {m : Bytes} {i j : Nat} {v : Address}

structure Staged (a : Invocation os) (m : Bytes) (s : Cpu) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 d
  arg : wordAt (bytes s.mem) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes t.mem = written (bytes s.mem) (inputCell (buffers a)) v) :
    View (buffers a) (bytes t.mem) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
      wordAt (bytes t.mem) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

theorem stage_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 257) (x : s.regs.r12 = BitVec.ofNat 64 i) :
    ∃ t, Runs a ((slotCall (buffers a)).take 1) s t ∧
      Staged a m t 262 (BitVec.ofNat 64 i) := by
  have p0 := c.atPC (off := 257) pc
  have cell := inputCell_fit e
  have loc : s.regs.rsp + 32 = inputCell (buffers a) := congrArg (· + 32) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 32) 8 := loc.symm ▸ cell.write
  let u1 := op4c89642420 s
  have r0 := site58 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := s.regs.r12) (.inr grant) rfl
  rw [loc,x] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u1) mem
  have p1 : At a u1 262 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,input⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,loc] at r0
  exact r0

end Quic.ConnFree.X86_64
