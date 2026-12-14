import Expected.QuicSetLossTimerRFCRISCV64LossSelect
import Proofs.QuicSetLossTimerRFCRISCV64Branch
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem select_at (mapping : LinuxMapping) (base candidate previous : Word) (s : RAMMachine)
    (atPC : s.regs.get? .PC = some (atOffset base 40))
    (atCandidate : s.regs.get? .x5 = some candidate)
    (atPrevious : s.regs.get? .x19 = some previous)
    (first : BranchGrant mapping base s 40 46)
    (second : candidate.toNat < previous.toNat →
      SiteGrant mapping base (setPC (stageAt s base 44) base 44) 44) :
    Fetched base s ([(atOffset base 40, none, none)] ++
      if candidate.toNat < previous.toNat then [(atOffset base 44, none, none)] else [])
      (lossChosen base s candidate previous) := by
  let beforeMove := setPC (stageAt s base 44) base 44
  have stage5 : (stageAt s base 44).regs.get? .x5 = some candidate :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atCandidate
  have stage19 : (stageAt s base 44).regs.get? .x19 = some previous :=
    (read_put_other _ _ _ _ (by decide : Register.x19 ≠ .nextPC)).trans atPrevious
  have left : (rX_bits (.Regidx 5)).run (stageAt s base 44) = .ok candidate (stageAt s base 44) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt s base 44) .x5 candidate stage5
  have right : (rX_bits (.Regidx 19)).run (stageAt s base 44) = .ok previous (stageAt s base 44) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt s base 44) .x19 previous stage19
  have run := branch_equal mapping base candidate previous s 0 atPC
  simp only [branchSite, BitVec.add_assoc] at run
  obtain ⟨_, branched, rfl⟩ := run left right first.site.aligned first.destination
    first.site.compressed first.stageCompressed first.noLanding first.site.fetched
  by_cases replace : candidate.toNat < previous.toNat
  · have skipFalse : ¬ previous.toNat ≤ candidate.toNat := by omega
    have atMove : beforeMove.regs.get? .PC = some (atOffset base 44) := read_put _ _ _
    have stageMove : (stageAt beforeMove base 46).regs.get? .x5 = some candidate :=
      (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans
        ((read_put_other _ _ _ _ (by decide : Register.x5 ≠ .PC)).trans stage5)
    have moveSource : (rX_bits (.Regidx 5)).run (stageAt beforeMove base 46) =
        .ok candidate (stageAt beforeMove base 46) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read (stageAt beforeMove base 46) .x5 candidate stageMove
    have moved := scalar_equal mapping base candidate 0 beforeMove 2 atMove
    simp only [scalarSite, BitVec.add_assoc] at moved
    let grant := second replace
    obtain ⟨_, moved, rfl⟩ := moved moveSource rfl grant.aligned grant.compressed grant.fetched
    simp only [takeBranch, decide_eq_false skipFalse, Bool.false_eq_true, if_false] at branched
    simpa [lossChosen, replace, skipFalse, beforeMove, registerAt, stageAt, setPC, scalarValue,
      assigned, scalarSite] using branched.append moved
  · have skipTrue : previous.toNat ≤ candidate.toNat := by omega
    simpa [lossChosen, replace, skipTrue, takeBranch, stageAt, setPC] using branched

theorem loss_select_equal : LossSelectExpected := by
  intro mapping base index candidate previous s selected advanced checked atPC atPrevious
    atIndex atCandidate first second third fourth fifth
  have selectedFetch := select_at mapping base candidate previous s atPC atCandidate atPrevious first second
  have selectedPC : selected.regs.get? .PC = some (atOffset base 46) := by
    unfold selected lossChosen
    split <;> exact read_put _ _ _
  have selectedIndex : selected.regs.get? .x18 = some index := by
    unfold selected lossChosen
    split <;>
      simp (disch := decide) only [setPC, stageAt, registerAt, read_put_other, atIndex]
  have atIncrement : (stageAt selected base 48).regs.get? .x18 = some index :=
    (read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)).trans selectedIndex
  have incrementInput : (rX_bits (.Regidx 18)).run (stageAt selected base 48) =
      .ok index (stageAt selected base 48) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt selected base 48) .x18 index atIncrement
  have increment := scalar_equal mapping base index 0 selected 3 selectedPC
  simp only [scalarSite, BitVec.add_assoc] at increment
  obtain ⟨_, inc, rfl⟩ := increment incrementInput rfl third.aligned third.compressed third.fetched
  have advancedPC : advanced.regs.get? .PC = some (atOffset base 48) := read_put _ _ _
  have limit := scalar_equal mapping base 0 0 advanced 4 advancedPC
  simp only [scalarSite, BitVec.add_assoc] at limit
  obtain ⟨_, cmp, rfl⟩ := limit rfl rfl fourth.aligned fourth.compressed fourth.fetched
  have checkedPC : checked.regs.get? .PC = some (atOffset base 50) := read_put _ _ _
  have readIndex : (stageAt checked base 54).regs.get? .x18 = some (index + 1) := by
    simp (disch := decide) only [checked, advanced, registerAt, setPC, stageAt, read_put_other, read_put]
  have readLimit : (stageAt checked base 54).regs.get? .x5 = some 3 := by
    simp (disch := decide) only [checked, registerAt, setPC, stageAt, read_put_other, read_put]
  have left : (rX_bits (.Regidx 18)).run (stageAt checked base 54) =
      .ok (index + 1) (stageAt checked base 54) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt checked base 54) .x18 _ readIndex
  have right : (rX_bits (.Regidx 5)).run (stageAt checked base 54) =
      .ok 3 (stageAt checked base 54) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt checked base 54) .x5 _ readLimit
  have loop := branch_equal mapping base (index + 1) 3 checked 1 checkedPC
  simp only [branchSite, BitVec.add_assoc] at loop
  obtain ⟨_, ran, rfl⟩ := loop left right fifth.site.aligned fifth.destination
    fifth.site.compressed fifth.stageCompressed fifth.noLanding fifth.site.fetched
  have combined := selectedFetch.append (inc.append (cmp.append ran))
  have balance : previous.toNat ≤ candidate.toNat ↔ ¬ candidate.toNat < previous.toNat := by omega
  have branchTaken : takeBranch .BLTU (index + 1) 3 = true ↔ (index + 1).toNat < 3 := by
    change decide ((index + 1).toNat < (3 : Word).toNat) = true ↔ _
    rw [show (3 : Word).toNat = 3 from rfl, decide_eq_true_eq]
  refine ⟨_, combined, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    by_cases taken : (index + 1).toNat < 3 <;> by_cases less : candidate.toNat < previous.toNat <;>
      simp (disch := decide) only [branchTaken, taken, less, balance, not_true, not_false_eq_true, if_true, if_false,
        selected, checked, advanced, lossChosen, earlier, registerAt, setPC, stageAt,
        read_put_other, read_put, atPrevious] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
