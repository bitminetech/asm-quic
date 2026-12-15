import Proofs.QuicHistoryReserveDestination
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Cycle
noncomputable section
namespace Quic.HistoryReserve.RVBody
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

theorem run242 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 242 s)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x23 = some y) (eq : x = y ↔ P) :
    let pc := if P then 284 else 246
    let q := phase c s 246
    let t := setReg (if P then phase c q 284 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 242 []] t ∧ At c data pc t := by
  let q := phase c s 246
  have f := h.1.phaseAt 246
  have a : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x23 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ a]
  have rd' : (rX_bits (.Regidx 23)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ b]
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 242) (t := phase c q 284) 82 (by decide) rfl
      (by decide) h.2 h.1.stable 246 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 284).atPC 284⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 242) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 242 + sign_extend (m := 64) (42 : BitVec 13) =
          Offset c.g.d.b.entry 284 := by
        change c.g.d.b.entry + 242#64 + (42#64) = c.g.d.b.entry + 284#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 284) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (42) (.Regidx 23) (.Regidx 5) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 242) (t := q) 82 (by decide) rfl
      (by decide) h.2 h.1.stable 246 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 246⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (42) (.Regidx 23) (.Regidx 5) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl

theorem run296 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 296 s)
    (left : s.regs.get? .x20 = some x) (right : s.regs.get? .x24 = some y) (eq : x = y ↔ P) :
    let pc := if P then 312 else 300
    let q := phase c s 300
    let t := setReg (if P then phase c q 312 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 296 []] t ∧ At c data pc t := by
  let q := phase c s 300
  have f := h.1.phaseAt 300
  have a : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x24 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 20)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ a]
  have rd' : (rX_bits (.Regidx 24)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x24 _ b]
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 296) (t := phase c q 312) 98 (by decide) rfl
      (by decide) h.2 h.1.stable 300 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 312).atPC 312⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 296) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 296 + sign_extend (m := 64) (16 : BitVec 13) =
          Offset c.g.d.b.entry 312 := by
        change c.g.d.b.entry + 296#64 + (16#64) = c.g.d.b.entry + 312#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 312) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (16) (.Regidx 24) (.Regidx 20) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 296) (t := q) 98 (by decide) rfl
      (by decide) h.2 h.1.stable 300 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 300⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (16) (.Regidx 24) (.Regidx 20) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl

end Quic.HistoryReserve.RVBody
