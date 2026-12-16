import Proofs.QuicLookupRISCV64Store

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
variable {k : TableKind} {s t : RAMMachine}

open Quic.StreamLoss.RVBody (executeBody Site)
variable {c : Call k}
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Quic.HeapFree.RISCV64 (mappedRead reg)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

theorem move_into {q t : RAMMachine} (src dst : regidx) (value : Address)
    (read : (rX_bits src).run q = .ok value q)
    (written : (wX_bits dst value).run q = .ok () t) :
    (execute_RTYPE src (.Regidx 0) dst .ADD).run q = .ok (.Retire_Success ()) t := by
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  simp only [execute_RTYPE,run_bind,run_pure,zero,read]
  erw [BitVec.zero_add,written]
  rfl


def ev (k : TableKind) (b : Buffers) (i : Nat) := event k (atByte b.entry i) i b.low

def write (c : Call k) (s : RAMMachine) (i : Nat) (r : Register) (v : RegisterType r) :=
  setReg (setReg (phase c s i) r v) .PC (atByte c.g.d.b.entry i)

theorem quiet {j i fall : Nat} {r : Register} {v : RegisterType r} {op : instruction}
    (hj : j < (sites k).length) (off : (sites k)[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV k)
    (inc : i + (if isRVC (halfword k i) then 2 else 4) = fall)
    (dec : (sites k)[j].decoded = op)
    (empty : ∀ pc a, event k pc i a = (pc,Option.none,Option.none))
    (ok : scratch r ∨ r = .x1 ∨ r = .x2)
    (pc : s.regs.get? .PC = some (atByte c.g.d.b.entry i)) (h : Kept c s)
    (effect : (executeBody op).run (phase c s fall) =
      .ok (.Retire_Success ()) (setReg (phase c s fall) r v))
    (nr : Register.nextPC ≠ r := by decide) :
    Route c s [ev k c.g.d.b i] (write c s fall r v) ∧ Kept c (write c s fall r v) := by
  refine ⟨tick (i := i) (t := setReg (phase c s fall) r v) j hj off site pc h.st fall inc _
      ?_ ?_ ?_ (by rw [dec];exact effect) ((read_put_other _ _ _ _ nr).trans (read_put _ _ _)),
    (((h.phaseAt _).set r v ok).set .PC _ (by simp [scratch]))⟩
  · simp only [observe,ev,empty]
  · simp only [ev,empty];intro a n bad;cases bad
  · simp only [ev,empty];intro a n bad;cases bad

variable (c : Call k)
def start := write c c.g.s 2 .x2 c.g.d.b.low
def saved := setReg (patchWord (phase c (start c) 4) (c.g.physical (c.g.d.b.low+8))
  c.g.d.b.ret) .PC (atByte c.g.d.b.entry 4)
def outArg := write c (saved c) 6 .x15 c.g.d.b.output
def handleArg := write c (outArg c) 8 .x13 c.g.d.b.handle
def stateArg := write c (handleArg c) 10 .x14 c.g.d.b.state

theorem initial : Kept c c.g.s :=
  ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,.refl _⟩

theorem startRun (c : Call k) (h : Kept c (c.g.s)) :
    Route c (c.g.s) [ev k c.g.d.b 0] (start c) ∧ Kept c (start c) := by
  let q := phase c (c.g.s) 2
  have rd : (rX_bits (.Regidx 2)).run q = .ok (c.g.d.b.low+16) q := by
    have got : q.regs.get? .x2 = some (c.g.d.b.low+16) := (read_put_other _ _ _ _ (by decide)).trans c.grants.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := c.g.s) (i := 0) (j := 0) (fall := 2) (r := .x2)
    (op := .C_ADDI (-16,.Regidx 2)) (by cases k <;> decide) (by cases k <;> rfl)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (by intro pc a;cases k <;> rfl) (by simp [scratch]) (by simp [atByte,c.grants.pc]) h ?_

  exact add_immediate (-16) (.Regidx 2) (.Regidx 2) _ rd (by
    have eq : c.g.d.b.low+16 + (-16 : BitVec 12).signExtend 64 = c.g.d.b.low := by
      change c.g.d.b.low+16 + (-16#64) = _;bv_omega
    rw [eq];rfl)

theorem saveRun (h : Kept c (start c)) :
    Route c (start c) [ev k c.g.d.b 2] (saved c) ∧ Kept c (saved c) := by
  let q := phase c (start c) 4
  have sp : (start c).regs.get? .x2 = some c.g.d.b.low :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have qsp : q.regs.get? .x2 = some c.g.d.b.low := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 1)).run q = .ok (c.g.d.b.ret) q := by
    have got : q.regs.get? .x1 = some (c.g.d.b.ret) := by
      simp (disch := decide) only [q,phase,stateArg,handleArg,outArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.input,c.grants.output,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 4
  refine ⟨tick (i := 2) (t := patchWord q (c.g.physical (c.g.d.b.low+8)) c.g.d.b.ret) 1
    (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide) (read_put _ _ _) h.st
    4 (by cases k <;> decide +kernel) _ ?_ ?_ ?_ ?_ ?_,
    (good.spill (i := 8) (.inr rfl) _).set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;erw [sp];rfl
  · intro a n bad;cases bad
  · intro a n eq
    change some (c.g.d.b.low+8,8) = some (a,n) at eq
    cases eq;exact (high c).2
  · have effect := run_store_word (.Regidx 1) 8 (c.grants.stores _ good.st _ (high c).1)
      (high c).1.1 (.Regidx 2) (base := c.g.d.b.low)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    cases k <;> exact effect
  · rw [wordRegs];exact read_put _ _ _

theorem outArgRun (c : Call k) (h : Kept c (saved c)) :
    Route c (saved c) [ev k c.g.d.b 4] (outArg c) ∧ Kept c (outArg c) := by
  let q := phase c (saved c) 6
  have rd : (rX_bits (.Regidx 12)).run q = .ok (c.g.d.b.output) q := by
    have got : q.regs.get? .x12 = some (c.g.d.b.output) := by
      simp (disch := decide) only [q,phase,stateArg,handleArg,outArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.input,c.grants.output,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := saved c) (i := 4) (j := 2) (fall := 6) (r := .x15)
    (op := .C_MV (.Regidx 15,.Regidx 12)) (by cases k <;> decide) (by cases k <;> rfl)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (by intro pc a;cases k <;> rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact move_into (.Regidx 12) (.Regidx 15) _ rd rfl

theorem handleArgRun (c : Call k) (h : Kept c (outArg c)) :
    Route c (outArg c) [ev k c.g.d.b 6] (handleArg c) ∧ Kept c (handleArg c) := by
  let q := phase c (outArg c) 8
  have rd : (rX_bits (.Regidx 11)).run q = .ok (c.g.d.b.handle) q := by
    have got : q.regs.get? .x11 = some (c.g.d.b.handle) := by
      simp (disch := decide) only [q,phase,stateArg,handleArg,outArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.input,c.grants.output,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := outArg c) (i := 6) (j := 3) (fall := 8) (r := .x13)
    (op := .C_MV (.Regidx 13,.Regidx 11)) (by cases k <;> decide) (by cases k <;> rfl)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (by intro pc a;cases k <;> rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact move_into (.Regidx 11) (.Regidx 13) _ rd rfl

theorem stateArgRun (c : Call k) (h : Kept c (handleArg c)) :
    Route c (handleArg c) [ev k c.g.d.b 8] (stateArg c) ∧ Kept c (stateArg c) := by
  let q := phase c (handleArg c) 10
  have rd : (rX_bits (.Regidx 10)).run q = .ok (c.g.d.b.state) q := by
    have got : q.regs.get? .x10 = some (c.g.d.b.state) := by
      simp (disch := decide) only [q,phase,stateArg,handleArg,outArg,saved,start,write,setReg,
        wordRegs,read_put,read_put_other,c.grants.state,c.grants.input,c.grants.output,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]

  refine quiet (c := c) (s := handleArg c) (i := 8) (j := 4) (fall := 10) (r := .x14)
    (op := .C_MV (.Regidx 14,.Regidx 10)) (by cases k <;> decide) (by cases k <;> rfl)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> rfl)
    (by intro pc a;cases k <;> rfl) (by simp [scratch]) (read_put _ _ _) h ?_
  exact move_into (.Regidx 10) (.Regidx 14) _ rd rfl

end Quic.Lookup.RVBody
