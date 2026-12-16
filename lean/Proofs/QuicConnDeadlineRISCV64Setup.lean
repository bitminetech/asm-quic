import Proofs.QuicConnDeadlineRISCV64Stack
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


open Quic.Lookup.RVBody (move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false
variable (c : Call)

def a1 := write c c.g.s 2 .x2 c.g.d.base
def a2 := setReg (spill c (phase c (a1 c) 4) 0 c.g.d.ret) .PC (atByte c.g.d.entry 4)
def a3 := setReg (spill c (phase c (a2 c) 6) 8 (reg c.g.s .x9)) .PC (atByte c.g.d.entry 6)
def a4 := setReg (spill c (phase c (a3 c) 8) 16 (reg c.g.s .x18)) .PC (atByte c.g.d.entry 8)
def a5 := setReg (spill c (phase c (a4 c) 10) 24 (reg c.g.s .x19)) .PC (atByte c.g.d.entry 10)
def a6 := write c (a5 c) 12 .x9 c.g.d.conn
def a7 := write c (a6 c) 14 .x18 c.g.d.node
def a8 := write c (a7 c) 16 .x19 c.g.d.wake

theorem initial : Kept c c.g.s :=
  ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,.refl _⟩

theorem startRun (c : Call) (h : Kept c (c.g.s)) :
    Route c (c.g.s) [ev c.g.d 0] (a1 c) ∧ Kept c (a1 c) := by
  let q := phase c (c.g.s) 2
  have rd : (rX_bits (.Regidx 2)).run q = .ok (c.g.d.base+48) q := by
    have got : q.regs.get? .x2 = some (c.g.d.base+48) := (read_put_other _ _ _ _ (by decide)).trans c.grants.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := c.g.s) (i := 0) (j := 0) (fall := 2) (r := .x2)
    (op := .C_ADDI16SP (-3)) (by decide) (by rfl)
    (by decide) (by decide +kernel) (by rfl)
    (by intro pc a;rfl) (by simp [scratch]) (by simp [atByte,c.grants.pc]) h ?_

  exact add_immediate (-48) (.Regidx 2) (.Regidx 2) _ rd (by
    have eq : c.g.d.base+48 + (-48 : BitVec 12).signExtend 64 = c.g.d.base := by
      change c.g.d.base+48 + (-48#64) = _;bv_omega
    rw [eq];rfl)


theorem step1 (h : Kept c (a1 c)) :
    Route c (a1 c) [(c.g.d.entry+2,none,some (c.g.d.base,8))] (a2 c) ∧
      Kept c (a2 c) := by
  let q := phase c (a1 c) 4
  have sp : (a1 c).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [a1,phase,write,spill,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 1)).run q = .ok c.g.d.ret q := by
    have got : q.regs.get? .x1 = some c.g.d.ret := by
      simp (disch := decide) only [q,phase,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.link]

    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 4
  have stk := stack c (i := 0) (by decide) (by decide)
  refine ⟨tick (i := 2) (t := spill c q 0 c.g.d.ret) 1 (by decide) rfl (by decide) (read_put _ _ _)
    h.st 4 (by decide +kernel) _ ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_,
    (spillKept c good 0 c.g.d.ret (by decide) (by decide)).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;erw [sp];rfl
  · intro a w eq;cases eq;simpa [atByte] using stk.2
  · have effect := run_store_word (.Regidx 1) 0 (c.grants.stores _ good.st _ stk.1)
      stk.1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · unfold spill;rw [wordRegs];exact read_put _ _ _

theorem step2 (h : Kept c (a2 c)) :
    Route c (a2 c) [(c.g.d.entry+4,none,some (c.g.d.base+8,8))] (a3 c) ∧
      Kept c (a3 c) := by
  let q := phase c (a2 c) 6
  have sp : (a2 c).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [a2,a1,phase,write,spill,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 9)).run q = .ok (reg c.g.s .x9) q := by
    have got : q.regs.get? .x9 = some (reg c.g.s .x9) := by
      simp (disch := decide) only [q,phase,a2,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.link]
      obtain ⟨x,hx⟩ := c.grants.saved .x9 (by simp)
      simp [reg,hx]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 6
  have stk := stack c (i := 8) (by decide) (by decide)
  refine ⟨tick (i := 4) (t := spill c q 8 (reg c.g.s .x9)) 2 (by decide) rfl (by decide) (read_put _ _ _)
    h.st 6 (by decide +kernel) _ ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_,
    (spillKept c good 8 (reg c.g.s .x9) (by decide) (by decide)).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;erw [sp];rfl
  · intro a w eq;cases eq;exact stk.2
  · have effect := run_store_word (.Regidx 9) 8 (c.grants.stores _ good.st _ stk.1)
      stk.1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · unfold spill;rw [wordRegs];exact read_put _ _ _

theorem step3 (h : Kept c (a3 c)) :
    Route c (a3 c) [(c.g.d.entry+6,none,some (c.g.d.base+16,8))] (a4 c) ∧
      Kept c (a4 c) := by
  let q := phase c (a3 c) 8
  have sp : (a3 c).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [a3,a2,a1,phase,write,spill,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 18)).run q = .ok (reg c.g.s .x18) q := by
    have got : q.regs.get? .x18 = some (reg c.g.s .x18) := by
      simp (disch := decide) only [q,phase,a3,a2,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.link]
      obtain ⟨x,hx⟩ := c.grants.saved .x18 (by simp)
      simp [reg,hx]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 8
  have stk := stack c (i := 16) (by decide) (by decide)
  refine ⟨tick (i := 6) (t := spill c q 16 (reg c.g.s .x18)) 3 (by decide) rfl (by decide) (read_put _ _ _)
    h.st 8 (by decide +kernel) _ ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_,
    (spillKept c good 16 (reg c.g.s .x18) (by decide) (by decide)).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;erw [sp];rfl
  · intro a w eq;cases eq;exact stk.2
  · have effect := run_store_word (.Regidx 18) 16 (c.grants.stores _ good.st _ stk.1)
      stk.1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · unfold spill;rw [wordRegs];exact read_put _ _ _

theorem step4 (h : Kept c (a4 c)) :
    Route c (a4 c) [(c.g.d.entry+8,none,some (c.g.d.base+24,8))] (a5 c) ∧
      Kept c (a5 c) := by
  let q := phase c (a4 c) 10
  have sp : (a4 c).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [a4,a3,a2,a1,phase,write,spill,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 19)).run q = .ok (reg c.g.s .x19) q := by
    have got : q.regs.get? .x19 = some (reg c.g.s .x19) := by
      simp (disch := decide) only [q,phase,a4,a3,a2,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.link]
      obtain ⟨x,hx⟩ := c.grants.saved .x19 (by simp)
      simp [reg,hx]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 10
  have stk := stack c (i := 24) (by decide) (by decide)
  refine ⟨tick (i := 8) (t := spill c q 24 (reg c.g.s .x19)) 4 (by decide) rfl (by decide) (read_put _ _ _)
    h.st 10 (by decide +kernel) _ ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_,
    (spillKept c good 24 (reg c.g.s .x19) (by decide) (by decide)).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;erw [sp];rfl
  · intro a w eq;cases eq;exact stk.2
  · have effect := run_store_word (.Regidx 19) 24 (c.grants.stores _ good.st _ stk.1)
      stk.1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · unfold spill;rw [wordRegs];exact read_put _ _ _

theorem step5 (h : Kept c (a5 c)) :
    Route c (a5 c) [ev c.g.d 10] (a6 c) ∧ Kept c (a6 c) := by
  let q := phase c (a5 c) 12
  have rd : (rX_bits (.Regidx 10)).run q = .ok c.g.d.conn q := by
    have got : q.regs.get? .x10 = some c.g.d.conn := by
      simp (disch := decide) only [q,phase,a5,a4,a3,a2,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.conn]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 10) (j := 5) (fall := 12) (r := .x9)
    (op := .C_MV (.Regidx 9,.Regidx 10)) (by decide) rfl
    (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp) (read_put _ _ _) h ?_
  exact move_into (.Regidx 10) (.Regidx 9) _ rd rfl

theorem step6 (h : Kept c (a6 c)) :
    Route c (a6 c) [ev c.g.d 12] (a7 c) ∧ Kept c (a7 c) := by
  let q := phase c (a6 c) 14
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.node q := by
    have got : q.regs.get? .x11 = some c.g.d.node := by
      simp (disch := decide) only [q,phase,a6,a5,a4,a3,a2,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.node]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 12) (j := 6) (fall := 14) (r := .x18)
    (op := .C_MV (.Regidx 18,.Regidx 11)) (by decide) rfl
    (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp) (read_put _ _ _) h ?_
  exact move_into (.Regidx 11) (.Regidx 18) _ rd rfl

theorem step7 (h : Kept c (a7 c)) :
    Route c (a7 c) [ev c.g.d 14] (a8 c) ∧ Kept c (a8 c) := by
  let q := phase c (a7 c) 16
  have rd : (rX_bits (.Regidx 12)).run q = .ok c.g.d.wake q := by
    have got : q.regs.get? .x12 = some c.g.d.wake := by
      simp (disch := decide) only [q,phase,a7,a6,a5,a4,a3,a2,a1,write,spill,setReg,wordRegs,read_put_other,c.grants.wakePtr]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (i := 14) (j := 7) (fall := 16) (r := .x19)
    (op := .C_MV (.Regidx 19,.Regidx 12)) (by decide) rfl
    (by decide) (by decide +kernel) rfl (by intros;rfl) (by simp) (read_put _ _ _) h ?_
  exact move_into (.Regidx 12) (.Regidx 19) _ rd rfl

theorem setup : Route c c.g.s ((block c.g.d.toArgs 8).take 8) (a8 c) ∧ Kept c (a8 c) := by
  obtain ⟨p0,h1⟩ := startRun c (initial c)
  obtain ⟨p1,h2⟩ := step1 c h1
  obtain ⟨p2,h3⟩ := step2 c h2
  obtain ⟨p3,h4⟩ := step3 c h3
  obtain ⟨p4,h5⟩ := step4 c h4
  obtain ⟨p5,h6⟩ := step5 c h5
  obtain ⟨p6,h7⟩ := step6 c h6
  obtain ⟨p7,h8⟩ := step7 c h7
  exact ⟨.cons p0 (.cons p1 (.cons p2 (.cons p3 (.cons p4 (.cons p5 (.cons p6 p7)))))),h8⟩

end Quic.ConnDeadline.RVBody
