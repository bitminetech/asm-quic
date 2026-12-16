import Proofs.QuicStreamLostRISCV64Read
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run50 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 50 s)
    (left : s.regs.get? .x6 = some x) (eq : zopz0zI_s x 0 = true ↔ P) :
    let pc := if P then 104 else 54
    let q := phase c s 54
    let t := setReg (if P then phase c q 104 else q) .PC (Offset c.g.d.b.entry pc)
    Tracked c s [cpu c.g.d.key 50 []] t ∧ At c data pc t := by
  let q := phase c s 54
  have f := h.1.phaseAt 54
  have a : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 50) (t := phase c q 104)
    ((phase_present c s 54).trans (phase_present c q 104)) 21 (by decide) rfl
      (by decide) h.2 h.1.stable 54 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 104).atPC 104⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 50) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 50 + sign_extend (m := 64) (54 : BitVec 13) =
          Offset c.g.d.b.entry 104 := by
        change c.g.d.b.entry + 50#64 + (54#64) = c.g.d.b.entry + 104#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 104) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (54) (.Regidx 0) (.Regidx 6) .BLT).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 50) (t := q)
    (phase_present c s 54) 21 (by decide) rfl
      (by decide) h.2 h.1.stable 54 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 54⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (54) (.Regidx 0) (.Regidx 6) .BLT).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',eq,ok,if_false]
      all_goals rfl



theorem negative (x : Address) : zopz0zI_s x 0 = true ↔ x.getLsbD 63 = true := by
  change decide (x.toInt < (0#64).toInt) = true ↔ _
  rw [decide_eq_true_eq,show (0#64).toInt = 0 by decide,BitVec.toInt_neg_iff]
  have step := (BitVec.msb_eq_true_iff_two_mul_ge (x := x)).symm
  rw [BitVec.msb_eq_getLsbD_last] at step
  exact step

theorem run40 {data : Bytes} (h : At c data 40 s) :
    let t := setReg (setReg (phase c s 42) .x10 0) .PC (Offset c.g.d.b.entry 42)
    Tracked c s [cpu c.g.d.key 40 []] t ∧ At c data 42 t := by
  let q := phase c s 42
  have rd : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  refine ⟨tick (c := c) (i := 40) (t := setReg q .x10 0)
    ((phase_present c s 42).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 18 (by decide) rfl
    (by decide) h.2 h.1.stable 42 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 0 (.Regidx 0) (.Regidx 10) _ rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 42).set .x10 0 (by simp [scratch]) (by decide)).atPC 42

theorem run46 {data : Bytes} {x : Address} (h : At c data 46 s)
    (src : s.regs.get? .x5 = some x) :
    let t := setReg (setReg (phase c s 50) .x6 (x <<< 52)) .PC (Offset c.g.d.b.entry 50)
    Tracked c s [cpu c.g.d.key 46 []] t ∧ At c data 50 t := by
  let q := phase c s 50
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 46) (t := setReg q .x6 (x <<< 52))
    ((phase_present c s 50).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 20 (by decide) rfl
    (by decide) h.2 h.1.stable 50 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_SHIFTIOP 52 (.Regidx 5) (.Regidx 6) .SLLI).run q = _
    simp only [execute_SHIFTIOP,run_bind,rd,run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 50).set .x6 (x <<< 52) (by simp [scratch]) (by decide)).atPC 50

structure Inputs (c : Call) (s : RAMMachine) : Prop where
  state : s.regs.get? .x18 = some c.g.d.b.state
  first : s.regs.get? .x19 = some c.g.d.q.first
  stop : s.regs.get? .x20 = some c.g.d.q.stop
  zero : s.regs.get? .x10 = some 0

theorem resetBlock (h : At c c.g.d.m 28 s) (slot : s.regs.get? .x10 = some c.g.d.b.state)
    (req : s.regs.get? .x11 = some c.g.d.b.request) :
    ∃ t, At c c.g.d.m (if c.g.d.key.reset then 104 else 54) t ∧ Inputs c t ∧
      t.regs.get? .x13 = some c.g.d.q.fin ∧ t.regs.get? .x5 = some c.g.d.s.flags ∧
      Tracked c s (resetEvents c.g.d.key) t := by
  obtain ⟨p1,h1⟩ := run28 h slot
  obtain ⟨p2,h2⟩ := run30 h1 (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,req])
  obtain ⟨p3,h3⟩ := run34 h2 (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,req])
  obtain ⟨p4,h4⟩ := run38 h3 (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,req])
  obtain ⟨p5,h5⟩ := run40 h4
  obtain ⟨p6,h6⟩ := run42 h5 (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert])
  obtain ⟨p7,h7⟩ := run46 (x := c.g.d.s.flags) h6 (by simp (config := {decide := true})
    [phase,setReg,Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert])
  have test : zopz0zI_s (c.g.d.s.flags <<< 52) 0 = true ↔ c.g.d.key.reset = true := by
    rw [negative,BitVec.getLsbD_shiftLeft];simp [Data.key,StreamLost.State.reset]
  obtain ⟨p8,h8⟩ := run50 _ h7 (by simp (config := {decide := true}) [phase,setReg,
    Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert]) test
  refine ⟨_,h8,?_,?_,?_,p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (p6.cons (p7.cons p8))))))⟩
  all_goals first | constructor | skip
  all_goals cases z : c.g.d.key.reset <;> simp (config := {decide := true}) [phase,setReg,
    Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert]

end Quic.StreamLoss.RVBody
