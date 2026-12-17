import Proofs.QuicConnFreeRISCV64Ring
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem test_ring (e : Loaded load a) (c : Control a m s) (ring : Ring a s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 56)) :
    ∃ t, Runs a ((ringTest (buffers a) a.input.layout).drop 2) s t ∧ Control a m t ∧
      Ring a t ∧
      (if a.input.fields.ring = 0 then t.regs.get? .PC = some (address (buffers a).entry 104) else t.regs.get? .PC = some (address (buffers a).entry 60)) := by
  have p0 := c.atPC e (off := 56) pc
  have eq := null_word ring.2
  have r0 := one_branch e p0 (by decide) (lhs := 20) (rhs := 0) (target := 104)
    .eq 48 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) ring.1 rfl rfl
    (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at r0
  have log : (ringTest (buffers a) a.input.layout).drop 2 = [observe (address load.actualEntry 56) 56 s] := by
    simp only [ringTest,observe,e.width,e.entry]; rfl
  rw [log]
  by_cases empty : a.input.fields.ring = 0
  · simp only [if_pos empty] at r0 ⊢
    exact ⟨_,r0.1,c.transport r0.2.frame rfl
      (jump_keeps c.sp (by decide) (by decide)) (jump_keeps c.state (by decide) (by decide))
      (jump_keeps c.conn (by decide) (by decide)),
      ⟨jump_keeps ring.1 (by decide) (by decide),ring.2⟩,
      by rw [e.entry]; exact r0.2.pc⟩
  · simp only [if_neg empty] at r0 ⊢
    exact ⟨_,r0.1,c.transport r0.2.frame rfl
      (skip_keeps c.sp (by decide) (by decide)) (skip_keeps c.state (by decide) (by decide))
      (skip_keeps c.conn (by decide) (by decide)),
      ⟨skip_keeps ring.1 (by decide) (by decide),ring.2⟩,
      by rw [e.entry]; exact r0.2.pc⟩

theorem test_history (e : Loaded load a) (c : Control a m s) (ring : Ring a s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 80))
    (arg : HasWord s 10 (BitVec.ofNat 64 a.input.fields.history)) (small : a.input.fields.history < 2^64) :
    ∃ t, Runs a ((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 6) s t ∧ Control a m t ∧
      Ring a t ∧  HasWord t 10 (BitVec.ofNat 64 a.input.fields.history) ∧
      (if a.input.fields.history = 0 then t.regs.get? .PC = some (address (buffers a).entry 92) else t.regs.get? .PC = some (address (buffers a).entry 82)) := by
  have p0 := c.atPC e (off := 80) pc
  have eq := null_word small
  have r0 := one_branch e p0 (by decide) (lhs := 10) (rhs := 0) (target := 92)
    .eq 12 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) arg rfl rfl
    (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at r0
  have log : (historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 6 = [observe (address load.actualEntry 80) 80 s] := by
    simp only [historyTest,observe,e.width,e.entry]; rfl
  rw [log]
  by_cases empty : a.input.fields.history = 0
  · simp only [if_pos empty] at r0 ⊢
    exact ⟨_,r0.1,c.transport r0.2.frame rfl
      (jump_keeps c.sp (by decide) (by decide)) (jump_keeps c.state (by decide) (by decide))
      (jump_keeps c.conn (by decide) (by decide)),
      ⟨jump_keeps ring.1 (by decide) (by decide),ring.2⟩,jump_keeps arg (by decide) (by decide),
      by rw [e.entry]; exact r0.2.pc⟩
  · simp only [if_neg empty] at r0 ⊢
    exact ⟨_,r0.1,c.transport r0.2.frame rfl
      (skip_keeps c.sp (by decide) (by decide)) (skip_keeps c.state (by decide) (by decide))
      (skip_keeps c.conn (by decide) (by decide)),
      ⟨skip_keeps ring.1 (by decide) (by decide),ring.2⟩,skip_keeps arg (by decide) (by decide),
      by rw [e.entry]; exact r0.2.pc⟩

end Quic.ConnFree.RISCV64
