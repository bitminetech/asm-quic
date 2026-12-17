import Proofs.QuicConnFreeX86Wipe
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

theorem advance (e : Loaded load a) (c : Control a m s) (ok : i < 3)
    (cursor : Cursor a s i) (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 232) :
    ∃ t, Runs a ((spaceEnd (buffers a) a.input.layout i).drop 2) s t ∧
      Ready a (afterSpace i) m t := by
  have values : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have shift : ptr (buffers a) (a.input.layout.space i) + 496 =
      ptr (buffers a) (a.input.layout.space (i + 1)) := by
    rw [show a.input.layout.space (i+1) = a.input.layout.space i + 496 by unfold Layout.space; omega]
    exact ptr_add _ _ 496
  have p0 := c.atPC (off := 232) pc
  let u1 : Cpu := {s with regs := {s.regs with rbp := s.regs.rbp+496}, flags := Flags.add .q s.regs.rbp 496 s.flags, rip := s.rip+7}
  have r0 := site52 e p0
  have p1 : At a u1 239 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with r12 := u1.regs.r12-1},flags := Flags.dec .q u1.regs.r12 u1.flags,rip := u1.rip+3}
  have r1 := site53 e p1
  have p2 : At a u2 242 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.rip + 3 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have r2 := site54 e p2
  have run := (r0.append r1).append r2
  simp only [observe,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc] at run
  have field : u2.regs.rbp = ptr (buffers a) (a.input.layout.space (i+1)) :=
    (congrArg (· + 496) cursor.1).trans shift
  have counter : u1.regs.r12 = BitVec.ofNat 64 (3 - i) := cursor.2
  have dec : u2.regs.r12 = BitVec.ofNat 64 (3 - (i+1)) := by
    change u1.regs.r12 - 1 = _
    rw [counter]
    rcases values with rfl|rfl|rfl <;> decide +kernel
  have test : Cc.ne.eval u2.flags = decide (i+1 < 3) := by
    change Cc.ne.eval (Flags.dec .q u1.regs.r12 u1.flags) = _
    rw [counter]
    rcases values with rfl|rfl|rfl <;> rfl
  have target : u2.rip + 2 + (-84) = (buffers a).entry + BitVec.ofNat 64 160 := by
    rw [p2.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have valid := code_canonical e 160 (by decide)
  refine ⟨_,run,?_⟩
  unfold op75ac afterSpace
  simp only [test,decide_eq_true_eq]
  split
  · simp only [Cpu.setRipChecked,target,valid,if_true]
    exact ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,rfl,field,dec⟩
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,?_,trivial⟩
    change u2.rip + 2 = _
    rw [p2.pc,BitVec.add_assoc]; rfl

theorem clear_space (e : Loaded load a) (c : Ready a (.clear i) m s) (ok : i < 3) :
    ∃ t, Runs a (spaceEnd (buffers a) a.input.layout i) s t ∧
      Ready a (afterSpace i) (resetSpace a.input.layout i m) t := by
  obtain ⟨u,r0,c0,pc0,x⟩ := wipe_tx e c.control ok c.locals c.pc
  obtain ⟨v,r1,c1,pc1,y⟩ := wipe_rx e c0 ok x pc0
  obtain ⟨t,r2,done⟩ := advance e c1 ok y pc1
  exact ⟨t,r0.append (r1.append r2),done⟩

end Quic.ConnFree.X86_64
