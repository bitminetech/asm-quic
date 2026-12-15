import Expected.QuicSetLossTimerRFCRISCV64ProbeAdvance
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


set_option linter.unusedSimpArgs false

theorem probe_advance_equal : ProbeAdvanceExpected := by
  intro mapping base index s advanced checked atPC atIndex incrementGrant limitGrant loopGrant
  have atIncrement : (stageAt s base 230).regs.get? .x18 = some index :=
    (read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)).trans atIndex
  have incrementInput : (rX_bits (.Regidx 18)).run (stageAt s base 230) =
      .ok index (stageAt s base 230) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt s base 230) .x18 index atIncrement
  have increment := scalar_equal mapping base index 0 s 21 atPC
  simp only [scalarSite, BitVec.add_assoc] at increment
  obtain ⟨_, inc, rfl⟩ := increment incrementInput rfl incrementGrant.aligned incrementGrant.compressed incrementGrant.fetched
  have advancedPC : advanced.regs.get? .PC = some (atOffset base 230) := read_put _ _ _
  have limit := scalar_equal mapping base 0 0 advanced 22 advancedPC
  simp only [scalarSite, BitVec.add_assoc] at limit
  obtain ⟨_, cmp, rfl⟩ := limit rfl rfl limitGrant.aligned limitGrant.compressed limitGrant.fetched
  have checkedPC : checked.regs.get? .PC = some (atOffset base 232) := read_put _ _ _
  have readIndex : (stageAt checked base 236).regs.get? .x18 = some (index + 1) := by
    simp (disch := decide) only [checked, advanced, registerAt, setPC, stageAt, read_put_other, read_put]
  have readLimit : (stageAt checked base 236).regs.get? .x5 = some 3 := by
    simp (disch := decide) only [checked, registerAt, setPC, stageAt, read_put_other, read_put]
  have left : (rX_bits (.Regidx 18)).run (stageAt checked base 236) =
      .ok (index + 1) (stageAt checked base 236) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt checked base 236) .x18 _ readIndex
  have right : (rX_bits (.Regidx 5)).run (stageAt checked base 236) =
      .ok 3 (stageAt checked base 236) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
      run_read (stageAt checked base 236) .x5 _ readLimit
  have loop := branch_equal mapping base (index + 1) 3 checked 10 checkedPC
  simp only [branchSite, BitVec.add_assoc] at loop
  obtain ⟨_, ran, rfl⟩ := loop left right loopGrant.site.aligned loopGrant.destination
    loopGrant.site.compressed loopGrant.stageCompressed loopGrant.noLanding loopGrant.site.fetched
  have combined := inc.append (cmp.append ran)
  have branchTaken : takeBranch .BLTU (index + 1) 3 = true ↔ (index + 1).toNat < 3 := by
    change decide ((index + 1).toNat < (3 : Word).toNat) = true ↔ _
    rw [show (3 : Word).toNat = 3 from rfl, decide_eq_true_eq]
  refine ⟨_, combined, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    by_cases taken : (index + 1).toNat < 3 <;>
      simp (disch := decide) only [branchTaken, taken, if_true, if_false, checked, advanced,
        registerAt, setPC, stageAt, read_put_other, read_put] <;> rfl

theorem probe_update_equal : ProbeUpdateExpected := by
  intro mapping base candidate previous s replace compared atPC atCandidate atPrevious first second
  have stageCandidate : (stageAt s base 226).regs.get? .x5 = some candidate :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atCandidate
  have stagePrevious : (stageAt s base 226).regs.get? .x19 = some previous :=
    (read_put_other _ _ _ _ (by decide : Register.x19 ≠ .nextPC)).trans atPrevious
  have lhs : (rX_bits (.Regidx 5)).run (stageAt s base 226) =
      .ok candidate (stageAt s base 226) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ stageCandidate
  have rhs : (rX_bits (.Regidx 19)).run (stageAt s base 226) =
      .ok previous (stageAt s base 226) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x19 _ stagePrevious
  have test : Fetched base s [(atOffset base 222, none, none)] compared := by
    have step := branch_equal mapping base candidate previous s 9 atPC
    simp only [branchSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step lhs rhs first.site.aligned first.destination first.site.compressed
      first.stageCompressed first.noLanding first.site.fetched
    by_cases h : previous.toNat ≤ candidate.toNat <;>
      simpa [compared, branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace
  by_cases less : replace
  · have update : ¬previous.toNat ≤ candidate.toNat := by unfold replace at less; omega
    have pc : compared.regs.get? .PC = some (atOffset base 226) := by
      simp [compared, branchAt, update, setPC, read_put]
    have reg : (stageAt compared base 228).regs.get? .x5 = some candidate := by
      simp (disch := decide) only [compared, branchAt, decide_eq_true_eq, update, if_false, registerAt, stageAt,
        setPC, read_put_other, atCandidate]
    have src : (rX_bits (.Regidx 5)).run (stageAt compared base 228) =
        .ok candidate (stageAt compared base 228) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ reg
    have grant := second less
    have step := scalar_equal mapping base candidate 0 compared 20 pc
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, set, rfl⟩ := step src rfl grant.aligned grant.compressed grant.fetched
    have result := test.append set
    refine ⟨registerAt compared base 228 .x19 candidate, ?_, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [less, if_true] using result
    all_goals
      simp (disch := decide) only [compared, branchAt, decide_eq_true_eq, update, if_false, registerAt, stageAt,
        setPC, read_put, read_put_other, assigned, scalarValue, scalarSite, earlier,
        show candidate.toNat < previous.toNat from less, if_true] <;> rfl
  · have keep : previous.toNat ≤ candidate.toNat := by unfold replace at less; omega
    refine ⟨compared, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [less, if_false, List.append_nil] using test
    all_goals
      simp (disch := decide) only [compared, branchAt, decide_eq_true_eq, keep, if_true, stageAt,
        setPC, read_put, read_put_other, earlier, show ¬candidate.toNat < previous.toNat from less,
        if_false, atPrevious] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
