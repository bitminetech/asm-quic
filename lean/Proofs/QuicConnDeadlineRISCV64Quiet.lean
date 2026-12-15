import Proofs.QuicLookupRISCV64Prefix
import Proofs.QuicConnDeadlineRISCV64Save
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
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs jump_link)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

def ev (d : Data .linuxRV) (i : Nat) : Obs := (atByte d.entry i,none,none)

def write (c : Call) (s : RAMMachine) (i : Nat) (r : Register) (v : RegisterType r) :=
  setReg (setReg (phase c s i) r v) .PC (atByte c.g.d.entry i)

theorem quiet {j i fall : Nat} {r : Register} {v : RegisterType r} {op : instruction}
    (hj : j < (sites).length) (off : (sites)[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV)
    (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dec : (sites)[j].decoded = op)
    (empty : ∀ pc s, observe pc i s = (pc,Option.none,Option.none))
    (ok : scratch r ∨ r = .x1 ∨ r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry i)) (h : Kept c s)
    (effect : (executeBody op).run (phase c s fall) =
      .ok (.Retire_Success ()) (setReg (phase c s fall) r v))
    (nr : Register.nextPC ≠ r := by decide) :
    Route c s [ev c.g.d i] (write c s fall r v) ∧ Kept c (write c s fall r v) := by
  refine ⟨tick (i := i) (t := setReg (phase c s fall) r v) j hj off site pc h.st fall inc _
      ?_ ?_ ?_ (by rw [dec];exact effect) ((read_put_other _ _ _ _ nr).trans (read_put _ _ _)),
    (((h.phaseAt _).set r v ok).set .PC _ (by simp [scratch,ScratchRegister]))⟩
  · exact empty _ _
  · intro a n bad;cases bad
  · intro a n bad;cases bad


theorem setA0 {i idx fall : Nat} {op : instruction} (src : regidx) (imm : BitVec 12)
    (value result : Address) (eq : value + imm.signExtend 64 = result)
    (hj : idx < sites.length) (off : sites[idx].offset = i)
    (site : i ∈ Linked.offsets .linuxRV)
    (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dec : sites[idx].decoded = op)
    (impl : executeBody op = execute_ITYPE imm src (.Regidx 10) .ADDI)
    (empty : ∀ pc s, observe pc i s = (pc,Option.none,Option.none))
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry i)) (h : Kept c s)
    (input : (rX_bits src).run (phase c s fall) = .ok value (phase c s fall)) :
    Route c s [ev c.g.d i] (write c s fall .x10 result) ∧ Kept c (write c s fall .x10 result) := by
  refine quiet hj off site inc dec empty (by simp [scratch,ScratchRegister]) pc h ?_
  rw [impl,← eq]
  exact add_immediate imm src (.Regidx 10) _ input rfl

theorem carry (k : Preserved c s) (h : Kept c t)
    (eq : t.mem = s.mem) (x : t.regs.get? .x9 = s.regs.get? .x9)
    (y : t.regs.get? .x18 = s.regs.get? .x18)
    (z : t.regs.get? .x19 = s.regs.get? .x19) : Preserved c t :=
  ⟨h,by unfold initialized; rw [eq];exact k.init,x.trans k.conn,y.trans k.node,z.trans k.wake,
    (sameView c eq _).trans k.saved1,(sameView c eq _).trans k.saved9,
    (sameView c eq _).trans k.saved18,(sameView c eq _).trans k.saved19⟩

theorem keepA0 {v prior pc : Address} {i : Nat} (k : Flow c s pc prior)
    (h : Kept c (write c s i .x10 v)) : Flow c (write c s i .x10 v) (atByte c.g.d.entry i) prior := by
  refine ⟨carry k.toPreserved h rfl ?_ ?_ ?_,read_put _ _ _,?_,k.current⟩
  all_goals simp (disch := decide) only [write,phase,setReg,read_put_other,k.sp]

end Quic.ConnDeadline.RVBody
