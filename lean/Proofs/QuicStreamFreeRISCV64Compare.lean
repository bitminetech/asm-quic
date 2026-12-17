import Proofs.QuicStreamFreeRISCV64Read
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 550000

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {i j : Nat} {v : Address}

theorem compare_head (e : Loaded load a) (h : ReadHead a m s j)
    (bound : j < 2^64) :
    ∃ t, Runs a ((compareLog (buffers a) a.input.layout).drop 3) s t ∧
      Control a m t ∧ t.regs.get? .PC = some (address (buffers a).entry (if j = a.input.layout.index then 146 else 160)) ∧
      Wanted a t ∧ Candidate t j := by
  have c := h.control
  have same := index_eq e bound
  have wanted := h.wanted
  unfold Wanted at wanted
  have p : At (a := a) load s 142 := c.atPC e h.pc
  have run := one_branch e p (by decide) (target := 160) (lhs := 5) (rhs := 20)
    .ne (18) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h.link wanted rfl (by unfold address; rw [BitVec.add_assoc]; rfl) (by decide)
  dsimp only at run
  have test : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 j)
      (BitVec.ofNat 64 a.input.layout.index) = decide (j ≠ a.input.layout.index) := by
    simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,same]
  rw [test] at run
  by_cases eq : j = a.input.layout.index
  · simp only [if_pos eq]
    have test' : decide (j ≠ a.input.layout.index) = false := decide_eq_false (show ¬ (j ≠ a.input.layout.index) from fun ne => ne eq)
    rw [test'] at run
    let t := skipStep load.actualEntry 142 s
    have next : At (a := a) load t 146 := run.2
    have ctl : Control a m t := c.transport next.frame rfl
      c.sp.skip c.state.skip c.stream.skip c.conn.skip
    refine ⟨t,?_,ctl,by rw [e.entry]; exact next.pc,wanted.skip,h.link.skip⟩
    have path := run.1
    simp only [observe,e.width] at path
    unfold compareLog
    rw [e.entry]
    exact path
  · simp only [if_neg eq]
    have test' : decide (j ≠ a.input.layout.index) = true := decide_eq_true eq
    rw [test'] at run
    let t := jumpStep load.actualEntry 142 s (address load.actualEntry 160)
    have next : At (a := a) load t 160 := run.2
    have ctl : Control a m t := c.transport next.frame rfl
      c.sp.jump c.state.jump c.stream.jump c.conn.jump
    refine ⟨t,?_,ctl,by rw [e.entry]; exact next.pc,wanted.jump,h.link.jump⟩
    have path := run.1
    simp only [observe,e.width] at path
    unfold compareLog
    rw [e.entry]
    exact path

theorem compare_next (e : Loaded load a) (h : ReadNext a m s i j)
    (bound : j < 2^64) :
    ∃ t, Runs a ((nextLog (buffers a) a.input.layout i).drop 3) s t ∧
      Control a m t ∧ t.regs.get? .PC = some (address (buffers a).entry (if j = a.input.layout.index then 194 else 160)) ∧
      Wanted a t ∧ Candidate t j ∧
      HasWord t 10 (ptr (buffers a) (a.input.layout.slot i)) := by
  have c := h.control
  have same := index_eq e bound
  have wanted := h.wanted
  unfold Wanted at wanted
  have p : At (a := a) load s 190 := c.atPC e h.pc
  have run := one_branch e p (by decide) (target := 160) (lhs := 5) (rhs := 20)
    .ne (-30) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h.link wanted rfl (by unfold address; rw [BitVec.add_assoc]; rfl) (by decide)
  dsimp only at run
  have test : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 j)
      (BitVec.ofNat 64 a.input.layout.index) = decide (j ≠ a.input.layout.index) := by
    simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,same]
  rw [test] at run
  by_cases eq : j = a.input.layout.index
  · simp only [if_pos eq]
    have test' : decide (j ≠ a.input.layout.index) = false := decide_eq_false (show ¬ (j ≠ a.input.layout.index) from fun ne => ne eq)
    rw [test'] at run
    let t := skipStep load.actualEntry 190 s
    have next : At (a := a) load t 194 := run.2
    have ctl : Control a m t := c.transport next.frame rfl
      c.sp.skip c.state.skip c.stream.skip c.conn.skip
    refine ⟨t,?_,ctl,by rw [e.entry]; exact next.pc,wanted.skip,h.link.skip,h.slot.skip⟩
    have path := run.1
    simp only [observe,e.width] at path
    unfold nextLog
    rw [e.entry]
    exact path
  · simp only [if_neg eq]
    have test' : decide (j ≠ a.input.layout.index) = true := decide_eq_true eq
    rw [test'] at run
    let t := jumpStep load.actualEntry 190 s (address load.actualEntry 160)
    have next : At (a := a) load t 160 := run.2
    have ctl : Control a m t := c.transport next.frame rfl
      c.sp.jump c.state.jump c.stream.jump c.conn.jump
    refine ⟨t,?_,ctl,by rw [e.entry]; exact next.pc,wanted.jump,h.link.jump,h.slot.jump⟩
    have path := run.1
    simp only [observe,e.width] at path
    unfold nextLog
    rw [e.entry]
    exact path

end Quic.StreamFree.RISCV64
