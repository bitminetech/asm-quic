import Proofs.QuicConnFreeX86ChildLoaded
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

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

variable {j : Nat}

structure ReadNext (a : Invocation os) (m : Bytes) (s : Cpu) (i j : Nat) : Prop where
  control : Control a m s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 297
  offset : wordAt (bytes s.mem) (outputCell (buffers a)) = BitVec.ofNat 64 (a.input.layout.base.slot i)
  link : s.regs.r12 = (BitVec.ofNat 64 j)
  slot : s.regs.rax = (ptr (buffers a) (a.input.layout.base.slot i))

theorem read_next (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 284) (value : s.mem.readSize .q (outputCell (buffers a)) = (BitVec.ofNat 64 (a.input.layout.base.slot i)))
    (valid : i < a.input.layout.streams)
    (link : readLE m (a.input.layout.base.next i) 8 = j) :
    ∃ t, Runs a ((streamCall (buffers a) a.input.layout i).take 3) s t ∧ ReadNext a m t i j := by
  have fit : a.input.layout.base.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.base.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold StreamFree.Layout.next; omega
  have p63 : At a s 284 := c.atPC pc
  let u64 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}
  have r63 := site63 e p63
  have p64 : At a u64 289 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  let u65 : Cpu := {u64 with regs := {u64.regs with rax := u64.regs.r15 + u64.regs.rax}, rip := u64.rip+4}
  have r64 := site64 e p64
  have p65 : At a u65 293 := by
    refine ⟨?_,c.live,c.frame⟩
    change u64.rip + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  let u66 : Cpu := {u65 with regs := {u65.regs with r12 := u65.mem.readSize .q (u65.regs.rax+24)}, rip := u65.rip+4}
  have base : u65.regs.rax = ptr (buffers a) (a.input.layout.base.slot i) := by
    change s.regs.r15 + s.mem.readSize .q (s.regs.rsp+40) = _
    rw [c.state,c.sp]
    exact congrArg ((buffers a).state + ·) value
  have field : u65.regs.rax + 24 = ptr (buffers a) (a.input.layout.base.next i) := by
    rw [base]
    exact ptr_add _ _ 24
  have r65 := site65 e p65
  have seen : u66.regs.r12 = BitVec.ofNat 64 j := by
    change s.mem.readSize .q (u65.regs.rax + 24) = _
    rw [field,c.read e fit,link]
  have offset := (read_word s.mem _ (outputCell_fit e).fit).symm.trans value
  refine ⟨u66,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,?_,offset,seen,base⟩
  · have path := ((r63.append r64).append r65)
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,base,p63.pc,p64.pc,p65.pc] at path
    exact path
  · change u65.rip + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl

end Quic.ConnFree.X86_64
