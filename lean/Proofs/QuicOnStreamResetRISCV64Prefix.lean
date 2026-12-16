import Proofs.QuicOnStreamResetRISCV64Store

noncomputable section
namespace Quic.OnStreamReset.RVBody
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
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

def ev (d : Data .linuxRV) (i : Nat) := event (atByte d.entry i) i d.base (d.d.b.state + d.d.v.answer)

def write (c : Call) (s : RAMMachine) (i : Nat) (r : Register) (v : RegisterType r) :=
  setReg (setReg (phase c s i) r v) .PC (atByte c.g.d.entry i)

theorem quiet {j i fall : Nat} {r : Register} {v : RegisterType r} {op : instruction}
    (hj : j < (sites).length) (off : (sites)[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV)
    (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dec : (sites)[j].decoded = op)
    (empty : ∀ pc a b, event pc i a b = (pc,Option.none,Option.none))
    (ok : scratch r ∨ r = .x1 ∨ r = .x2)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry i)) (h : Kept c s)
    (effect : (executeBody op).run (phase c s fall) =
      .ok (.Retire_Success ()) (setReg (phase c s fall) r v))
    (nr : Register.nextPC ≠ r := by decide) :
    Route c s [ev c.g.d i] (write c s fall r v) ∧ Kept c (write c s fall r v) := by
  refine ⟨tick (i := i) (t := setReg (phase c s fall) r v) j hj off site pc h.st fall inc _
      ?_ ?_ ?_ (by rw [dec];exact effect) ((read_put_other _ _ _ _ nr).trans (read_put _ _ _)),
    (((h.phaseAt _).set r v ok).set .PC _ (by simp [scratch]))⟩
  · simp only [observe,ev,empty]
  · simp only [ev,empty];intro a n bad;cases bad
  · simp only [ev,empty];intro a n bad;cases bad

variable (c : Call)
def start := write c c.g.s 2 .x2 c.g.d.base
def saved := setReg (patchWord (phase c (start c) 4) (c.g.physical (c.g.d.base+24))
  c.g.d.ret) .PC (atByte c.g.d.entry 4)
def parked := setReg (patchWord (phase c (saved c) 6) (c.g.physical (c.g.d.base+16))
  c.g.d.event) .PC (atByte c.g.d.entry 6)
def eventArg := write c (parked c) 8 .x12 c.g.d.event
def stateArg := write c (eventArg c) 10 .x10 c.g.d.d.b.state


theorem initial : Kept c c.g.s :=
  ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,.refl _⟩

theorem startRun (c : Call) (h : Kept c (c.g.s)) :
    Route c (c.g.s) [ev c.g.d 0] (start c) ∧ Kept c (start c) := by
  let q := phase c (c.g.s) 2
  have rd : (rX_bits (.Regidx 2)).run q = .ok (c.g.d.base+32) q := by
    have got : q.regs.get? .x2 = some (c.g.d.base+32) := (read_put_other _ _ _ _ (by decide)).trans c.grants.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := c.g.s) (i := 0) (j := 0) (fall := 2) (r := .x2)
    (op := .C_ADDI (-32,.Regidx 2)) (by decide) (by rfl)
    (by decide) (by decide +kernel) (by rfl)
    (by intro pc a b;rfl) (by simp [scratch]) (by simp [atByte,c.grants.pc]) h ?_

  exact add_immediate (-32) (.Regidx 2) (.Regidx 2) _ rd (by
    have eq : c.g.d.base+32 + (-32 : BitVec 12).signExtend 64 = c.g.d.base := by
      change c.g.d.base+32 + (-32#64) = _;bv_omega
    rw [eq];rfl)

theorem saveRun (h : Kept c (start c)) :
    Route c (start c) [ev c.g.d 2] (saved c) ∧ Kept c (saved c) := by
  let q := phase c (start c) 4
  have sp : (start c).regs.get? .x2 = some c.g.d.base :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 1)).run q = .ok (c.g.d.ret) q := by
    have got : q.regs.get? .x1 = some (c.g.d.ret) := by
      simp (disch := decide) only [q,phase,stateArg,eventArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 4
  refine ⟨tick (i := 2) (t := patchWord q (c.g.physical (c.g.d.base+24)) c.g.d.ret) 1
    (by decide) (by rfl) (by decide) (read_put _ _ _) h.st
    4 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_,
    (good.spill (i := 24) (.inr (.inr (.inl rfl))) _).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;erw [sp];rfl
  · intro a n bad;cases bad
  · intro a n eq
    change some (c.g.d.base+24,8) = some (a,n) at eq
    cases eq;exact .inl (top c).2
  · have effect := run_store_word (.Regidx 1) 24 (c.grants.stores _ good.st _ (top c).1)
      (top c).1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · rw [wordRegs];exact read_put _ _ _

theorem parkRun (h : Kept c (saved c)) :
    Route c (saved c) [ev c.g.d 4] (parked c) ∧ Kept c (parked c) := by
  let q := phase c (saved c) 6
  have sp : (saved c).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [saved,start,write,phase,setReg,wordRegs,read_put,read_put_other]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 10)).run q = .ok (c.g.d.event) q := by
    have got : q.regs.get? .x10 = some (c.g.d.event) := by
      simp (disch := decide) only [q,phase,stateArg,eventArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 6
  refine ⟨tick (i := 4) (t := patchWord q (c.g.physical (c.g.d.base+16)) c.g.d.event) 2
    (by decide) (by rfl) (by decide) (read_put _ _ _) h.st
    6 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_,
    (good.spill (i := 16) (.inr (.inr (.inr rfl))) _).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;erw [sp];rfl
  · intro a n bad;cases bad
  · intro a n eq
    change some (c.g.d.base+16,8) = some (a,n) at eq
    cases eq;exact .inl (middle c).2
  · have effect := run_store_word (.Regidx 10) 16 (c.grants.stores _ good.st _ (middle c).1)
      (middle c).1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    exact effect
  · rw [wordRegs];exact read_put _ _ _

theorem eventArgRun (c : Call) (h : Kept c (parked c)) :
    Route c (parked c) [ev c.g.d 6] (eventArg c) ∧ Kept c (eventArg c) := by
  let q := phase c (parked c) 8
  have rd : (rX_bits (.Regidx 10)).run q = .ok (c.g.d.event) q := by
    have got : q.regs.get? .x10 = some (c.g.d.event) := by
      simp (disch := decide) only [q,phase,stateArg,eventArg,parked,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := parked c) (i := 6) (j := 3) (fall := 8) (r := .x12)
    (op := .C_MV (.Regidx 12,.Regidx 10)) (by decide) (by rfl)
    (by decide) (by decide +kernel) (by rfl)
    (by intro pc a b;rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact move_into (.Regidx 10) (.Regidx 12) _ rd rfl

theorem stateArgRun (c : Call) (h : Kept c (eventArg c)) :
    Route c (eventArg c) [ev c.g.d 8] (stateArg c) ∧ Kept c (stateArg c) := by
  let q := phase c (eventArg c) 10
  have rd : (rX_bits (.Regidx 11)).run q = .ok (c.g.d.d.b.state) q := by
    have got : q.regs.get? .x11 = some (c.g.d.d.b.state) := by
      simp (disch := decide) only [q,phase,stateArg,eventArg,parked,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.event,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := eventArg c) (i := 8) (j := 4) (fall := 10) (r := .x10)
    (op := .C_MV (.Regidx 10,.Regidx 11)) (by decide) (by rfl)
    (by decide) (by decide +kernel) (by rfl)
    (by intro pc a b;rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact move_into (.Regidx 11) (.Regidx 10) _ rd rfl

end Quic.OnStreamReset.RVBody
