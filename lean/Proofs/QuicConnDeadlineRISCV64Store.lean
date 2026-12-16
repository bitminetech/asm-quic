import Proofs.RISCV64ResidentWord
import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicConnDeadlineRISCV64Admit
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

open Quic.Lookup.RVBody (viewEq)
open Quic.PhaseStart.RISCV64 (mapped_word_bit)
open Quic.CloseTimer.RISCV64 (wordRegs)
theorem mappedWrite (c : Call) (s : RAMMachine) (loc v : Address)
    (written : canWrite c.g loc) :
    mappedBytes (mapping c.g (patchWord s (c.g.physical loc) v)) loc 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mapped_word_bit _ loc 8 _ _ byte bit]
  have value := patchWord_byte s (c.g.physical loc) v (i / 8) byte
  have addr := c.grants.writeLinear loc written (i / 8) byte
  change (((patchWord s (c.g.physical loc) v).mem[(c.g.physical (atByte loc (i/8))).toNat]?).getD 0).getLsbD (i%8) = _
  rw [addr]
  unfold atByte
  rw [value]
  simp only [Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true,
    Bool.true_and]
  simpa only [Nat.add_comm (i % 8)] using congrArg v.getLsbD idx


theorem mappedOther (c : Call) (s : RAMMachine) (loc other v : Address)
    (written : canWrite c.g loc)
    (sep : ∀ i < 8, ∀ j < 8, atByte loc i ≠ atByte other j) :
    mappedBytes (mapping c.g (patchWord s (c.g.physical loc) v)) other 8 =
      mappedBytes (mapping c.g s) other 8 := by
  apply viewEq
  intro j hj
  simp only [mapping,mappedRead]
  rw [patchWord_outside]
  intro i hi eq
  apply sep i hi j hj
  apply c.grants.writeInjective _ written _ i hi
  rw [c.grants.writeLinear _ written i hi]
  exact BitVec.eq_of_toNat_eq eq.symm

structure Kept (c : Call) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ scratch r → r ≠ .x1 → r ≠ .x2 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 → s.regs.get? r = c.g.s.regs.get? r
  footprint : ∀ i, c.g.footprint i → c.g.s.mem[i]? = s.mem[i]?
  outside : Frame c s
  retains : RetainsRAM c.g.s s

theorem Kept.st (h : Kept c s) : stable c.g s := by
  exact ⟨fun r a b d e f g => (h.regs r a b d e f g).symm,h.footprint,h.retains⟩

theorem Kept.set (h : Kept c s) (r : Register) (v : RegisterType r)
    (ok : scratch r ∨ r = .x1 ∨ r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19) : Kept c (setReg s r v) := by
  refine ⟨?_,h.footprint,h.outside,h.retains⟩
  intro a na x y z u w
  have ne : a ≠ r := by rintro rfl;exact ok.elim na (fun bad => bad.elim x (fun q => q.elim y (fun p => p.elim z (fun a => a.elim u w))))
  exact (read_put_other _ _ _ _ ne).trans (h.regs a na x y z u w)

theorem Kept.phaseAt (h : Kept c s) (i : Nat) : Kept c (phase c s i) :=
  h.set .nextPC _ (by simp [scratch,ScratchRegister])

theorem Kept.patch (h : Kept c s) (loc v : Address) (ok : canWrite c.g loc)
    (inside : ∀ i < 8, c.g.d.writable (atByte loc i)) :
    Kept c (patchWord s (c.g.physical loc) v) := by
  refine ⟨by rw [wordRegs];exact h.regs,?_,?_,h.retains.trans (.patchWordRAM s _ _)⟩
  · intro i protectedByte
    rw [h.footprint _ protectedByte,patchWord_outside]
    intro j hj eq
    apply c.grants.writesApart _ ok j hj
    rw [c.grants.writeLinear _ ok j hj]
    exact eq ▸ protectedByte
  · intro i out
    rw [patchWord_outside,h.outside _ out]
    intro j hj
    have ne := out _ (inside j hj)
    rw [c.grants.writeLinear _ ok j hj] at ne
    exact ne


theorem stack (c : Call) {i : Nat} (hi : i+8 ≤ 48) (ai : i%8 = 0) :
    canWrite c.g (atByte c.g.d.base i) ∧ inside c.g.d.frame (atByte c.g.d.base i) 8 := by
  have v := c.grants.loans.frameIn.1
  have fit := (portion v (i := i) (n := 8) hi).2
  have ha : c.g.d.base.toNat % 16 = 0 := c.grants.loans.base
  have a : c.g.d.frame.base.toNat % 8 = 0 := by change c.g.d.base.toNat % 8 = 0;omega
  exact ⟨⟨aligned v a hi ai,.inl fit⟩,fit⟩

end Quic.ConnDeadline.RVBody
