import Proofs.QuicConnFreeX86Ring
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

theorem test_ring (e : Loaded load a) (c : Control a m s) (ring : Ring a s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 55) :
    ∃ t, Runs a ((ringTest (buffers a) a.input.layout).drop 1) s t ∧ Control a m t ∧
      Ring a t ∧
      (if a.input.fields.ring = 0 then t.rip = (buffers a).entry + BitVec.ofNat 64 122 else t.rip = (buffers a).entry + BitVec.ofNat 64 60) := by
  have p0 := c.atPC (off := 55) pc
  have eq := null_word ring.2
  let u1 := op4d85ed s
  have r0 := site16 e p0
  have p1 : At a u1 58 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have r1 := site17 e p1
  have test : Cc.e.eval u1.flags = decide (a.input.fields.ring = 0) := by
    refine (Quic.HeapFree.X86_64.flag_zero s s.regs.r13).trans ?_
    simp only [ring.1,eq]
  have run := r0.append r1
  simp only [observe,List.cons_append,List.nil_append,p0.pc,p1.pc] at run
  have target : u1.rip + 2 + 62 = (buffers a).entry + BitVec.ofNat 64 122 := by
    rw [p1.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have valid := code_canonical e 122 (by decide)
  refine ⟨_,run,?_⟩
  unfold op743e
  simp only [test,decide_eq_true_eq]
  split
  · simp only [Cpu.setRipChecked,target,valid,if_true]
    exact ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,trivial⟩
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,?_⟩
    change u1.rip + 2 = _
    rw [p1.pc,BitVec.add_assoc]; rfl

theorem test_history (e : Loaded load a) (c : Control a m s) (ring : Ring a s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 78)
    (arg : s.regs.rdi = BitVec.ofNat 64 a.input.fields.history) (small : a.input.fields.history < 2^64) :
    ∃ t, Runs a ((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 4) s t ∧ Control a m t ∧
      Ring a t ∧  t.regs.rdi = BitVec.ofNat 64 a.input.fields.history ∧
      (if a.input.fields.history = 0 then t.rip = (buffers a).entry + BitVec.ofNat 64 101 else t.rip = (buffers a).entry + BitVec.ofNat 64 83) := by
  have p0 := c.atPC (off := 78) pc
  have eq := null_word small
  let u1 := op4885ff s
  have r0 := site22 e p0
  have p1 : At a u1 81 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have r1 := site23 e p1
  have test : Cc.e.eval u1.flags = decide (a.input.fields.history = 0) := by
    refine (Quic.HeapFree.X86_64.flag_zero s s.regs.rdi).trans ?_
    simp only [arg,eq]
  have run := r0.append r1
  simp only [observe,List.cons_append,List.nil_append,p0.pc,p1.pc] at run
  have target : u1.rip + 2 + 18 = (buffers a).entry + BitVec.ofNat 64 101 := by
    rw [p1.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have valid := code_canonical e 101 (by decide)
  refine ⟨_,run,?_⟩
  unfold op7412
  simp only [test,decide_eq_true_eq]
  split
  · simp only [Cpu.setRipChecked,target,valid,if_true]
    exact ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,arg,trivial⟩
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,arg,?_⟩
    change u1.rip + 2 = _
    rw [p1.pc,BitVec.add_assoc]; rfl

end Quic.ConnFree.X86_64
