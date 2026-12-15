import Proofs.QuicLookupRISCV64Prefix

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

def ix (k : TableKind) (j : Nat) := if k = .connection then j else j-1
def pos (k : TableKind) (i : Nat) := if k = .connection then i else i-2

variable (c : Call k)
def upper := write c (stateArg c) 12 .x16 4096
def widthArg := write c (if k = .connection then upper c else stateArg c) (pos k 16) .x16 c.g.d.v.stride
def widths := if k = .connection then [ev k c.g.d.b 10,ev k c.g.d.b 12] else [ev k c.g.d.b 10]

theorem widthRun (h : Kept c (stateArg c)) :
    Route c (stateArg c) (widths c) (widthArg c) ∧ Kept c (widthArg c) := by
  have eq : c.g.d.v.stride = BitVec.ofNat 64 k.stride := by
    rw [← c.g.d.layout.strideValue];simp
  cases k with
  | connection =>
    have first : Route c (stateArg c) [ev .connection c.g.d.b 10] (upper c) ∧ Kept c (upper c) :=
      quiet (j := 5) (r := .x16) (op := .C_LUI (1,.Regidx 16)) (by decide) rfl
        (by decide) (by decide +kernel) rfl (by intro a b;rfl) (by simp [scratch])
        (read_put _ _ _) h rfl
    have second : Route c (upper c) [ev .connection c.g.d.b 12] (widthArg c) ∧ Kept c (widthArg c) := by
      let q := phase c (upper c) 16
      have got : q.regs.get? .x16 = some 4096 :=
        (read_put_other _ _ _ _ (by decide)).trans
          ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
      have rd : (rX_bits (.Regidx 16)).run q = .ok 4096 q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
      unfold widthArg
      rw [eq]
      exact quiet (j := 6) (r := .x16) (op := .ITYPE (-1576,.Regidx 16,.Regidx 16,.ADDI))
        (by decide) rfl (by decide) (by decide +kernel) rfl (by intro a b;rfl)
        (by simp [scratch]) (read_put _ _ _) first.2
        (add_immediate (-1576) (.Regidx 16) (.Regidx 16) _ rd rfl)
    exact ⟨.append first.1 second.1,second.2⟩
  | stream =>
    unfold widthArg
    rw [eq]
    exact quiet (j := 5) (r := .x16) (i := 10) (op := .ITYPE (352,.Regidx 0,.Regidx 16,.ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intro a b;rfl)
      (by simp [scratch]) (read_put _ _ _) h
      (add_immediate 352 (.Regidx 0) (.Regidx 16) 0 rfl rfl)

theorem widthSp : (widthArg c).regs.get? .x2 = some c.g.d.b.low := by
  cases k <;> simp (disch := decide) only [widthArg,upper,stateArg,handleArg,outArg,saved,start,
    write,phase,setReg,read_put,read_put_other,wordRegs,↓reduceIte,reduceCtorEq]

def spill := setReg (patchWord (phase c (widthArg c) (pos k 18)) (c.g.physical c.g.d.b.low)
  c.g.d.v.stride) .PC (atByte c.g.d.b.entry (pos k 18))

theorem spillRun (h : Kept c (widthArg c)) :
    Route c (widthArg c) [ev k c.g.d.b (pos k 16)] (spill c) ∧ Kept c (spill c) := by
  let q := phase c (widthArg c) (pos k 18)
  have qsp : q.regs.get? .x2 = some c.g.d.b.low := (read_put_other _ _ _ _ (by decide)).trans (widthSp c)
  have rd : (rX_bits (.Regidx 16)).run q = .ok c.g.d.v.stride q := by
    have got : q.regs.get? .x16 = some c.g.d.v.stride :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt (pos k 18)
  have preserved : Kept c (patchWord q (c.g.physical c.g.d.b.low) c.g.d.v.stride) := by
    simpa only [atByte,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using
      good.spill (i := 0) (.inl rfl) c.g.d.v.stride
  refine ⟨tick (i := pos k 16) (t := patchWord q (c.g.physical c.g.d.b.low) c.g.d.v.stride)
      (ix k 7) (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide)
      (read_put _ _ _) h.st (pos k 18) (by cases k <;> decide +kernel) _ ?_ ?_ ?_ ?_ ?_,
    preserved.set .PC _ (by simp [scratch])⟩
  · unfold observe ev reg;erw [widthSp c];rfl
  · intro a n bad;cases k <;> cases bad
  · intro a n eq
    have eq' : some (c.g.d.b.low,8) = some (a,n) := by cases k <;> exact eq
    cases eq';exact (low c).2
  · have effect := run_store_word (.Regidx 16) 0 (c.grants.stores _ good.st _ (low c).1)
      (low c).1.1 (.Regidx 2) (base := c.g.d.b.low)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp)
      (BitVec.add_zero _) rd
    cases k <;> exact effect
  · rw [wordRegs];exact read_put _ _ _

end Quic.Lookup.RVBody
