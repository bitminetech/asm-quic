import Proofs.QuicStreamLostRISCV64Stores
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail

theorem run86 (h : At c c.g.d.marked 86 s) (slot : s.regs.get? .x18 = some c.g.d.b.state) :
    let t := setReg (setReg (phase c s 90) .x10 (c.g.d.b.state+128)) .PC (Offset c.g.d.b.entry 90)
    Tracked c s [cpu c.g.d.key 86 []] t ∧ At c c.g.d.marked 90 t := by
  let q := phase c s 90
  have get : q.regs.get? .x18 = some c.g.d.b.state :=
    (read_put_other _ _ _ _ (by decide)).trans slot
  have rd : (rX_bits (.Regidx 18)).run q = .ok c.g.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  refine ⟨tick (c := c) (i := 86) (t := setReg q .x10 (c.g.d.b.state+128))
    ((phase_present c s 90).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 31 (by decide) rfl
    (by decide) h.2 h.1.stable 90 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_ITYPE 128 (.Regidx 18) (.Regidx 10) .ADDI).run q = _
    simp only [execute_ITYPE,run_bind,rd,run_pure];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 90).set .x10 _ (by simp [scratch]) (by decide)).atPC 90

theorem run94 (h : At c c.g.d.marked 94 s) :
    let t := setReg (setReg (phase c s 96) .x5 4) .PC (Offset c.g.d.b.entry 96)
    Tracked c s [cpu c.g.d.key 94 []] t ∧ At c c.g.d.marked 96 t := by
  let q := phase c s 96
  have rd : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  refine ⟨tick (c := c) (i := 94) (t := setReg q .x5 4)
    ((phase_present c s 96).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 34 (by decide) rfl
    (by decide) h.2 h.1.stable 96 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_ITYPE 4 (.Regidx 0) (.Regidx 5) .ADDI).run q = _
    simp only [execute_ITYPE,run_bind,rd,run_pure];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 96).set .x5 _ (by simp [scratch]) (by decide)).atPC 96

theorem run98 (h : At c c.g.d.marked 98 s) :
    let t := setReg (setReg (phase c s 100) .x11 ((frame c.g.d.b).base+112)) .PC (Offset c.g.d.b.entry 100)
    Tracked c s [cpu c.g.d.key 98 []] t ∧ At c c.g.d.marked 100 t := by
  let q := phase c s 100
  have get : q.regs.get? .x2 = some (frame c.g.d.b).base :=
    (read_put_other _ _ _ _ (by decide)).trans h.1.sp
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  refine ⟨tick (c := c) (i := 98) (t := setReg q .x11 ((frame c.g.d.b).base+112))
    ((phase_present c s 100).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 36 (by decide) rfl
    (by decide) h.2 h.1.stable 100 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_ITYPE 112 (.Regidx 2) (.Regidx 11) .ADDI).run q = _
    simp only [execute_ITYPE,run_bind,rd,run_pure];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 100).set .x11 _ (by simp [scratch]) (by decide)).atPC 100

end Quic.StreamLoss.RVBody
