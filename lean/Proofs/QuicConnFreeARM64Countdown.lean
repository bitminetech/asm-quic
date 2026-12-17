import Proofs.QuicConnFreeARM64Wipe
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem advance (e : Loaded load a) (c : Control a m s) (ok : i < 3)
    (cursor : Cursor a s i) (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 200) :
    ∃ t, Runs a ((spaceEnd (buffers a) a.input.layout i).drop 2) s t ∧
      Ready a (afterSpace i) m t := by
  have values : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have shift : ptr (buffers a) (a.input.layout.space i) + 496 =
      ptr (buffers a) (a.input.layout.space (i + 1)) := by
    rw [show a.input.layout.space (i+1) = a.input.layout.space i + 496 by unfold Layout.space; omega]
    exact ptr_add _ _ 496
  have p0 := c.atPC (off := 200) pc
  let u1 := op9107c294 s
  have r0 := site50 e p0
  have p1 : At a u1 204 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := opf10006b5 u1
  have r1 := site51 e p1
  have p2 : At a u2 208 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have r2 := site52 e p2
  have run := (r0.append r1).append r2
  simp only [observe,List.cons_append,List.nil_append] at run
  have field : reg u2 20 = ptr (buffers a) (a.input.layout.space (i+1)) :=
    (congrArg (· + 496) cursor.1).trans shift
  have counter : reg u1 21 = BitVec.ofNat 64 (3 - i) := cursor.2
  have dec : reg u2 21 = BitVec.ofNat 64 (3 - (i+1)) := by
    change (AddWithCarry64 (reg u1 21) (~~~1#64) true).1 = _
    rw [counter]
    rcases values with rfl|rfl|rfl <;> decide +kernel
  have updated : Control a m u2 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have ready (dest : Address) : Cursor a {u2 with pc := dest} (i+1) := by
    change reg u2 20 = _ ∧ reg u2 21 = _
    exact ⟨field,dec⟩
  have test : ConditionHolds .NE u2.pstate = decide (i+1 < 3) := by
    change ConditionHolds .NE (AddWithCarry64 (reg u1 21) (~~~1#64) true).2 = _
    rw [counter]
    rcases values with rfl|rfl|rfl <;> decide +kernel
  refine ⟨_,run,?_⟩
  unfold op54fffe41 afterSpace
  simp only [test,decide_eq_true_eq]
  split
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,?_,ready _⟩
    change u2.pc + (-56) = _
    rw [p2.pc,BitVec.add_assoc]; rfl
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,?_,trivial⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]; rfl

theorem clear_space (e : Loaded load a) (c : Ready a (.clear i) m s) (ok : i < 3) :
    ∃ t, Runs a (spaceEnd (buffers a) a.input.layout i) s t ∧
      Ready a (afterSpace i) (resetSpace a.input.layout i m) t := by
  obtain ⟨u,r0,c0,pc0,x⟩ := wipe_tx e c.control ok c.locals c.pc
  obtain ⟨v,r1,c1,pc1,y⟩ := wipe_rx e c0 ok x pc0
  obtain ⟨t,r2,done⟩ := advance e c1 ok y pc1
  exact ⟨t,r0.append (r1.append r2),done⟩

end Quic.ConnFree.ARM64
