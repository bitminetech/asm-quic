import Proofs.QuicStreamFreeARM64Stage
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

variable {m : Bytes} {i j : Nat} {v : Address}

theorem stage_index (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 148) :
    ∃ t, Runs a ((reverseLog (buffers a)).take 2) s t ∧
      Staged a m t 156 (BitVec.ofNat 64 a.input.layout.stream) := by
  have cell := inputCell_fit e
  have delta : ptr (buffers a) a.input.layout.stream - (buffers a).state =
      BitVec.ofNat 64 a.input.layout.stream := by
    rw [ptr,BitVec.add_comm,BitVec.add_sub_cancel]
  have p37 : At a s 148 := c.atPC pc
  let u38 := opcb1b0289 s
  have r37 := site37 e p37
  have p38 : At a u38 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 := opf90033e9 u38
  have place : u38.sp + 96 = inputCell (buffers a) := congrArg (·+96) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (u38.sp + 96) 8 :=
    place.symm ▸ cell.write
  have r38 := site38 e p38 (aligned_sp e c.sp) (p38.frame.write e _ _ (.inr grant))
  have val : reg u38 9 = (BitVec.ofNat 64 a.input.layout.stream) := by
    change reg s 20 - reg s 27 = _
    rw [c.stream,c.state,delta]
  obtain ⟨f,mem⟩ := store_at e p38.frame (t := u39) (w := reg u38 9) (.inr grant) rfl
  rw [place,val] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u39) (v := (BitVec.ofNat 64 a.input.layout.stream)) mem
  have ctl : Control a m u39 := ⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩
  refine ⟨u39,?_,ctl,?_,input⟩
  · have path := (r37.append r38)
    simp only [observe,place,List.cons_append,List.nil_append] at path
    exact path
  · change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl

theorem stage_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 208) (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a (((seekLog (buffers a)).drop 2).take 2) s t ∧
      Staged a m t 216 (BitVec.ofNat 64 i) ∧ Wanted a t := by
  have cell := inputCell_fit e
  have p52 : At a s 208 := c.atPC pc
  let u53 := opaa0903e0 s
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 := opf90033e0 u53
  have place : u53.sp + 96 = inputCell (buffers a) := congrArg (·+96) c.sp
  have grant : inside ((buffers a).stackWrite os.profile) (u53.sp + 96) 8 :=
    place.symm ▸ cell.write
  have r53 := site53 e p53 (aligned_sp e c.sp) (p53.frame.write e _ _ (.inr grant))
  have val : reg u53 0 = (BitVec.ofNat 64 i) := x
  obtain ⟨f,mem⟩ := store_at e p53.frame (t := u54) (w := reg u53 0) (.inr grant) rfl
  rw [place,val] at mem
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u54) (v := (BitVec.ofNat 64 i)) mem
  have ctl : Control a m u54 := ⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩
  refine ⟨u54,?_,⟨ctl,?_,input⟩,wanted⟩
  · have path := (r52.append r53)
    simp only [observe,place,List.cons_append,List.nil_append] at path
    exact path
  · change u53.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.ARM64
