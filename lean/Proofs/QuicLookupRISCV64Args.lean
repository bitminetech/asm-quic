import Proofs.QuicLookupRISCV64Width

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

variable (c : Call k)
def strideArg := write c (spill c) (pos k 20) .x12 c.g.d.b.low
def countArg := write c (strideArg c) (pos k 24) .x11 (c.g.d.b.count k)
def tableArg := write c (countArg c) (pos k 28) .x10 (c.g.d.b.table k)

theorem strideRun (h : Kept c (spill c)) :
    Route c (spill c) [ev k c.g.d.b (pos k 18)] (strideArg c) ∧ Kept c (strideArg c) := by
  let q := phase c (spill c) (pos k 20)
  have rd : (rX_bits (.Regidx 2)).run q = .ok (c.g.d.b.low) q := by
    have got : q.regs.get? .x2 = some (c.g.d.b.low) := by
      cases k <;> simp (disch := decide) only [q,phase,spill,widthArg,upper,stateArg,handleArg,
        outArg,saved,start,write,setReg,wordRegs,read_put,read_put_other,↓reduceIte,reduceCtorEq]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  exact quiet (j := ix k 8) (r := .x12) (op := .C_MV (.Regidx 12,.Regidx 2))
    (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide)
    (by cases k <;> decide +kernel) (by cases k <;> rfl) (by intro a b;cases k <;> rfl)
    (by simp [scratch]) (read_put _ _ _) h (move_into (.Regidx 2) (.Regidx 12) _ rd rfl)

theorem countRun (h : Kept c (strideArg c)) :
    Route c (strideArg c) [ev k c.g.d.b (pos k 20)] (countArg c) ∧ Kept c (countArg c) := by
  let q := phase c (strideArg c) (pos k 24)
  have rd : (rX_bits (.Regidx 14)).run q = .ok (c.g.d.b.state) q := by
    have got : q.regs.get? .x14 = some (c.g.d.b.state) := by
      cases k <;> simp (disch := decide) only [q,phase,countArg,strideArg,spill,widthArg,upper,stateArg,handleArg,
        outArg,saved,start,write,setReg,wordRegs,read_put,read_put_other,↓reduceIte,reduceCtorEq]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  let imm := BitVec.ofNat 12 k.countField
  refine quiet (j := ix k 9) (r := .x11) (op := .ITYPE (imm,.Regidx 14,.Regidx 11,.ADDI))
    (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide)
    (by cases k <;> decide +kernel) (by cases k <;> rfl) (by intro a b;cases k <;> rfl)
    (by simp [scratch]) (read_put _ _ _) h ?_
  exact add_immediate imm (.Regidx 14) (.Regidx 11) _ rd (by cases k <;> rfl)

theorem tableRun (h : Kept c (countArg c)) :
    Route c (countArg c) [ev k c.g.d.b (pos k 24)] (tableArg c) ∧ Kept c (tableArg c) := by
  let q := phase c (countArg c) (pos k 28)
  have rd : (rX_bits (.Regidx 14)).run q = .ok (c.g.d.b.state) q := by
    have got : q.regs.get? .x14 = some (c.g.d.b.state) := by
      cases k <;> simp (disch := decide) only [q,phase,countArg,strideArg,spill,widthArg,upper,stateArg,handleArg,
        outArg,saved,start,write,setReg,wordRegs,read_put,read_put_other,↓reduceIte,reduceCtorEq]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  let imm := BitVec.ofNat 12 k.tableField
  refine quiet (j := ix k 10) (r := .x10) (op := .ITYPE (imm,.Regidx 14,.Regidx 10,.ADDI))
    (by cases k <;> decide) (by cases k <;> rfl) (by cases k <;> decide)
    (by cases k <;> decide +kernel) (by cases k <;> rfl) (by intro a b;cases k <;> rfl)
    (by simp [scratch]) (read_put _ _ _) h ?_
  exact add_immediate imm (.Regidx 14) (.Regidx 10) _ rd (by cases k <;> rfl)

def delta (k : TableKind) : BitVec 21 := if k = .connection then -92 else -138

theorem destination :
    atByte c.g.d.b.entry (pos k 28) + (delta k).signExtend 64 = c.g.d.b.target ∧
    c.g.d.b.resume .linuxRV k = atByte c.g.d.b.entry (pos k 32) := by
  constructor
  · rw [targetEq c,← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
    cases k <;> decide +kernel
  · cases k <;> simp only [Buffers.resume,Buffers.branch,Linked.branch,Put24.Contract.Profile.callLength,
      atByte,pos,↓reduceIte,reduceCtorEq] <;> bv_omega

def launch :=
  setReg (setReg (setReg (phase c (tableArg c) (pos k 32))
    .nextPC c.g.d.b.target) .x1 (c.g.d.b.resume .linuxRV k)) .PC c.g.d.b.target

theorem jumpRun (h : Kept c (tableArg c)) :
    Route c (tableArg c) [ev k c.g.d.b (pos k 28)] (launch c) ∧ Kept c (launch c) := by
  let q := phase c (tableArg c) (pos k 32)
  have kept := h.phaseAt (pos k 32)
  obtain ⟨dest,link⟩ := destination c
  refine ⟨tick (i := pos k 28) (t := setReg (setReg q .nextPC c.g.d.b.target) .x1
    (c.g.d.b.resume .linuxRV k)) (ix k 11) (by cases k <;> decide) (by cases k <;> rfl)
    (by cases k <;> decide) (read_put _ _ _) h.st (pos k 32) (by cases k <;> decide +kernel)
    c.g.d.b.target (by cases k <;> rfl) (by intro a n bad;cases k <;> cases bad)
    (by intro a n bad;cases k <;> cases bad) ?_ ?_,?_⟩
  · have pc : q.regs.get? .PC = some (atByte c.g.d.b.entry (pos k 28)) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have effect := jump_link (delta k) _ (atByte c.g.d.b.entry (pos k 32)) pc (read_put _ _ _)
      (by rw [dest,targetEq c];decide +kernel) (c.grants.controls _ kept.st).2.2.2.2.1
    rw [dest,← link] at effect
    cases k <;> exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((kept.set .nextPC _ (by simp [scratch])).set .x1 _ (by simp)).set
      .PC _ (by simp [scratch]))

end Quic.Lookup.RVBody
