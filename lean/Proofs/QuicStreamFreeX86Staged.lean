import Proofs.QuicStreamFreeX86Stage
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i j : Nat} {v : Address}

theorem stage_index (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 140) :
    ∃ t, Runs a ((reverseLog (buffers a)).take 3) s t ∧
      Staged a m t 151 (BitVec.ofNat 64 a.input.layout.stream) := by
  have cell := inputCell_fit e
  have delta : ptr (buffers a) a.input.layout.stream - (buffers a).state =
      BitVec.ofNat 64 a.input.layout.stream := by
    rw [ptr,BitVec.add_comm,BitVec.add_sub_cancel]
  have p38 : At a s 140 := c.atPC pc
  let u39 := op4889e8 s
  have r38 := site38 e p38
  have p39 : At a u39 143 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 := op4c29f8 u39
  have r39 := site39 e p39
  have p40 : At a u40 146 := by
    refine ⟨?_,c.live,c.frame⟩
    change u39.rip + 3 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op4889442420 u40
  have place : u40.regs.rsp + 32 = inputCell (buffers a) := congrArg (·+32) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (u40.regs.rsp + 32) 8 :=
    place.symm ▸ cell.write
  have r40 := site40 e p40
  have val : u40.regs.rax = (BitVec.ofNat 64 a.input.layout.stream) := by
    change s.regs.rbp - s.regs.r15 = _
    rw [c.stream,c.state,delta]
  obtain ⟨f,mem⟩ := store_at e p40.frame (t := u41) (w := u40.regs.rax) (.inr grant) rfl
  rw [place,val] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u41) (v := (BitVec.ofNat 64 a.input.layout.stream)) mem
  have ctl : Control a m u41 := ⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩
  refine ⟨u41,?_,ctl,?_,input⟩
  · have path := ((r38.append r39).append r40)
    have store : u40.regs.rsp + 32#64 = inputCell (buffers a) := place
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p38.pc,p39.pc,p40.pc,store] at path
    exact path
  · change u40.rip + 5 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl

theorem stage_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 211) (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a (((seekLog (buffers a)).drop 2).take 2) s t ∧
      Staged a m t 219 (BitVec.ofNat 64 i) ∧ Wanted a t := by
  have cell := inputCell_fit e
  have p54 : At a s 211 := c.atPC pc
  let u55 := op4889c7 s
  have r54 := site54 e p54
  have p55 : At a u55 214 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := op48897c2420 u55
  have place : u55.regs.rsp + 32 = inputCell (buffers a) := congrArg (·+32) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (u55.regs.rsp + 32) 8 :=
    place.symm ▸ cell.write
  have r55 := site55 e p55
  have val : u55.regs.rdi = (BitVec.ofNat 64 i) := x
  obtain ⟨f,mem⟩ := store_at e p55.frame (t := u56) (w := u55.regs.rdi) (.inr grant) rfl
  rw [place,val] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u56) (v := (BitVec.ofNat 64 i)) mem
  have ctl : Control a m u56 := ⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩
  refine ⟨u56,?_,⟨ctl,?_,input⟩,wanted⟩
  · have path := (r54.append r55)
    have store : u55.regs.rsp + 32#64 = inputCell (buffers a) := place
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p54.pc,p55.pc,store] at path
    exact path
  · change u55.rip + 5 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.X86_64
