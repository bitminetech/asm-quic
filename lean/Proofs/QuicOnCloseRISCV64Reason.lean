import Proofs.QuicOnCloseRISCV64Mark

noncomputable section
namespace Quic.OnClose.RVBody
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

open Quic.Lookup.RVBody (viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)
def localValue (s : RAMMachine) := write c s 56 .x5 1
def reasoned (s : RAMMachine) := setReg (patchWord (phase c (localValue c s) 58)
  (c.g.physical c.g.d.base) 1) .PC (atByte c.g.d.entry 58)

theorem reasonRun (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 54))
    (sp : s.regs.get? .x2 = some c.g.d.base) :
    Route c s [ev c.g.d 54,ev c.g.d 56] (reasoned c s) ∧ Kept c (reasoned c s) := by
  have a : Route c s [ev c.g.d 54] (localValue c s) ∧ Kept c (localValue c s) := by
    refine quiet (i := 54) (j := 19) (fall := 56) (r := .x5) (op := .C_LI (1,.Regidx 5))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h ?_
    exact add_immediate 1 (.Regidx 0) (.Regidx 5) 0 rfl rfl
  let q := phase c (localValue c s) 58
  have ptr : (localValue c s).regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [localValue,write,phase,setReg,read_put_other,sp]
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok 1 q := by
    have got : q.regs.get? .x5 = some 1 := by
      simp (disch := decide) only [q,localValue,write,phase,setReg,read_put,read_put_other]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := a.2.phaseAt 58
  refine ⟨.cons a.1 (tick (i := 56) (t := patchWord q (c.g.physical c.g.d.base) 1) 20
    (by decide) (by rfl) (by decide) (read_put _ _ _) a.2.st
    58 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_),?_⟩
  · unfold observe ev reg;erw [ptr];rfl
  · intro a n bad;cases bad
  · intro a n eq
    change some (c.g.d.base,8) = some (a,n) at eq
    cases eq;exact .inl (low c).2
  · exact run_store_word (.Regidx 5) 0 (c.grants.stores _ good.st _ (low c).1)
      (low c).1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp)
      (by exact BitVec.add_zero _) rd
  · rw [wordRegs];exact read_put _ _ _
  · simpa [atByte] using (good.spill (i := 0) (.inl rfl) 1).set .PC
      (atByte c.g.d.entry 58) (by simp [scratch])

end Quic.OnClose.RVBody
