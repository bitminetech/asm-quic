import Proofs.QuicStreamFreeARM64Read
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

set_option maxHeartbeats 550000

variable {m : Bytes} {i j : Nat} {v : Address}

theorem compare_head (e : Loaded load a) (h : ReadHead a m s j)
    (bound : j < 2^64) :
    ∃ t, Runs a ((compareLog (buffers a) a.input.layout).drop 2) s t ∧
      Control a m t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (if j = a.input.layout.index then 188 else 200) ∧
      Wanted a t ∧ Candidate t j := by
  have c := h.control
  have same := index_eq e bound
  have wanted := h.wanted
  unfold Wanted at wanted
  have p45 : At a s 180 := c.atPC h.pc
  let u46 : State := {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 22)) true).2, pc := s.pc+4}
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op54000081 u46
  have r46 := site46 e p46
  have test : ConditionHolds .NE u46.pstate = decide (j ≠ a.input.layout.index) := by
    refine (Quic.RxLimits.ARM64.cmp_ne (reg s 9) (reg s 22)).trans ?_
    rw [h.link,wanted]
    simp only [ne_eq,same]
  have path : Runs a ((compareLog (buffers a) a.input.layout).drop 2) s u47 := by
    have run := r45.append r46
    simp only [observe,List.cons_append,List.nil_append] at run
    exact run
  have target : u46.pc+(16) =
      (buffers a).entry + BitVec.ofNat 64 200 := by
    rw [p46.pc,BitVec.add_assoc]
    rfl
  refine ⟨_,path,?_⟩
  unfold u47 op54000081
  simp only [test,decide_eq_true_eq]
  by_cases eq : j = a.input.layout.index
  · simp only [if_pos eq,if_neg (show ¬ (j ≠ a.input.layout.index) from fun ne => ne eq)]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  · simp only [if_neg eq,if_pos eq,target]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link⟩
    trivial

theorem compare_next (e : Loaded load a) (h : ReadNext a m s i j)
    (bound : j < 2^64) :
    ∃ t, Runs a ((nextLog (buffers a) a.input.layout i).drop 3) s t ∧
      Control a m t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (if j = a.input.layout.index then 252 else 200) ∧
      Wanted a t ∧ Candidate t j ∧
      reg t 0 = (ptr (buffers a) (a.input.layout.slot i)) := by
  have c := h.control
  have same := index_eq e bound
  have wanted := h.wanted
  unfold Wanted at wanted
  have p61 : At a s 244 := c.atPC h.pc
  let u62 : State := {s with pstate := (AddWithCarry64 (reg s 9) (~~~(reg s 22)) true).2, pc := s.pc+4}
  have r61 := site61 e p61
  have p62 : At a u62 248 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let u63 := op54fffe81 u62
  have r62 := site62 e p62
  have test : ConditionHolds .NE u62.pstate = decide (j ≠ a.input.layout.index) := by
    refine (Quic.RxLimits.ARM64.cmp_ne (reg s 9) (reg s 22)).trans ?_
    rw [h.link,wanted]
    simp only [ne_eq,same]
  have path : Runs a ((nextLog (buffers a) a.input.layout i).drop 3) s u63 := by
    have run := r61.append r62
    simp only [observe,List.cons_append,List.nil_append] at run
    exact run
  have target : u62.pc+(-48) =
      (buffers a).entry + BitVec.ofNat 64 200 := by
    rw [p62.pc,BitVec.add_assoc]
    rfl
  refine ⟨_,path,?_⟩
  unfold u63 op54fffe81
  simp only [test,decide_eq_true_eq]
  by_cases eq : j = a.input.layout.index
  · simp only [if_pos eq,if_neg (show ¬ (j ≠ a.input.layout.index) from fun ne => ne eq)]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link,h.slot⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  · simp only [if_neg eq,if_pos eq,target]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link,h.slot⟩
    trivial

end Quic.StreamFree.ARM64
