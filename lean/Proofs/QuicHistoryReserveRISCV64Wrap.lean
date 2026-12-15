import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Found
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run146 {data : Bytes} {x : Address} (h : At c data 146 s)
    (ptr : s.regs.get? .x28 = some x) :
    let t := setReg (setReg (phase c s 150) .x28 (x+128)) .PC (Offset c.g.d.b.entry 150)
    Route c s [cpu c.g.d.key 146 []] t ∧ At c data 150 t := by
  let q := phase c s 150
  have get : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ get]
  refine ⟨tick (c := c) (i := 146) (t := setReg q .x28 (x+128)) 48 (by decide) rfl
    (by decide) h.2 h.1.stable 150 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 128 (.Regidx 28) (.Regidx 28) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 150).set .x28 (x+128) (by simp [scratch,saved]) (by decide)).atPC 150

theorem run150 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 150 s)
    (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x19 = some y) (eq : x = y ↔ P) :
    let pc := if P then 154 else 156
    let q := phase c s 154
    let t := setReg (if P then q else phase c q 156) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 150 []] t ∧ At c data pc t := by
  let q := phase c s 154
  have f := h.1.phaseAt 154
  have a : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x19 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ a]
  have rd' : (rX_bits (.Regidx 19)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ b]
  by_cases ok : ¬ P
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 150) (t := phase c q 156) 49 (by decide) rfl
      (by decide) h.2 h.1.stable 154 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 156).atPC 156⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 150) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 150 + sign_extend (m := 64) (6 : BitVec 13) =
          Offset c.g.d.b.entry 156 := by
        change c.g.d.b.entry + 150#64 + (6#64) = c.g.d.b.entry + 156#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 156) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (6) (.Regidx 19) (.Regidx 28) .BNE).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',bne,Bool.eq_false_iff.mpr (mt (beq_iff_eq.trans eq).mp ok),Bool.not_false,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_pos (Classical.byContradiction ok)]
    refine ⟨tick (c := c) (i := 150) (t := q) 49 (by decide) rfl
      (by decide) h.2 h.1.stable 154 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 154⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (6) (.Regidx 19) (.Regidx 28) .BNE).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',bne,(beq_iff_eq.trans eq).mpr (Classical.byContradiction ok),Bool.not_true,Bool.false_eq_true,if_false]
      all_goals rfl

theorem run154 {data : Bytes} {x : Address} (h : At c data 154 s)
    (ptr : s.regs.get? .x5 = some x) :
    let t := setReg (setReg (phase c s 156) .x28 x) .PC (Offset c.g.d.b.entry 156)
    Route c s [cpu c.g.d.key 154 []] t ∧ At c data 156 t := by
  let q := phase c s 156
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 154) (t := setReg q .x28 x) 50 (by decide) rfl
    (by decide) h.2 h.1.stable 156 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 5) (.Regidx 0) (.Regidx 28) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 156).set .x28 x (by simp [scratch,saved]) (by decide)).atPC 156

theorem run156 {data : Bytes} {x : Address} (h : At c data 156 s)
    (ptr : s.regs.get? .x29 = some x) :
    let t := setReg (setReg (phase c s 158) .x29 (x+(-1))) .PC (Offset c.g.d.b.entry 158)
    Route c s [cpu c.g.d.key 156 []] t ∧ At c data 158 t := by
  let q := phase c s 158
  have get : q.regs.get? .x29 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 29)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x29 _ get]
  refine ⟨tick (c := c) (i := 156) (t := setReg q .x29 (x+(-1))) 51 (by decide) rfl
    (by decide) h.2 h.1.stable 158 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate (-1) (.Regidx 29) (.Regidx 29) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 158).set .x29 (x+(-1)) (by simp [scratch,saved]) (by decide)).atPC 158

theorem run158 {data : Bytes} (h : At c data 158 s) :
    let t := setReg (phase c (phase c s 160) 118) .PC (Offset c.g.d.b.entry 118)
    Route c s [cpu c.g.d.key 158 []] t ∧ At c data 118 t := by
  let q := phase c s 160
  refine ⟨tick (c := c) (i := 158) (t := phase c q 118) 52 (by decide) rfl
    (by decide) h.2 h.1.stable 160 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),?_⟩
  · intro op hit;cases hit
  · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 158) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have delta : Offset c.g.d.b.entry 158 + sign_extend (m := 64) (-40 : BitVec 21) =
        Offset c.g.d.b.entry 118 := by
      change c.g.d.b.entry + 158#64 + (-40#64) = c.g.d.b.entry + 118#64
      bv_omega
    have permit := permit_jump q (Offset c.g.d.b.entry 118) (alignedCode c (by decide))
      (c.loaded.live q (h.1.phaseAt 160).stable).2.1
    have next : q.regs.get? .nextPC = some (Offset c.g.d.b.entry 160) := read_put _ _ _
    change (execute_JAL (-40) (.Regidx 0)).run q = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact ((h.1.phaseAt 160).phaseAt 118).atPC 118

end Quic.HistoryReserve.RVBody
