import Expected.QuicSetLossTimerRFCRISCV64Deadline
import Proofs.QuicSetLossTimerArithmetic
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64Branch
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem saturate_at (mapping : LinuxMapping) (base : Word) (s : RAMMachine)
    (fallback : Bool) (pc : s.regs.get? .PC = some (atOffset base (deadlineAddSite fallback + 12)))
    (grant : SiteGrant mapping base s (deadlineAddSite fallback + 12)) :
    Fetched base s [(atOffset base (deadlineAddSite fallback + 12), none, none)]
      (registerAt s base (deadlineAddSite fallback + 14) .x5 latest) := by
  let i : Fin 33 := if fallback then 31 else 19
  have step := scalar_equal mapping base 0 0 s i
  cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
    obtain ⟨_, trace, rfl⟩ := step pc rfl rfl grant.aligned grant.compressed grant.fetched <;>
    exact trace

theorem deadline_equal : DeadlineExpected := by
  intro mapping base origin period s fallback off sum carry added tested sentinel checked
    atPC atOrigin atPeriod addGrant carryGrant sentinelGrant compareGrant carryClamp sentinelClamp
  have add : Fetched base s [(atOffset base off, none, none)] added := by
    have lhsReg : (stageAt s base (off + 2)).regs.get? .x5 = some origin :=
      (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atOrigin
    have rhsReg : (stageAt s base (off + 2)).regs.get? .x10 = some period :=
      (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans atPeriod
    have lhs : (rX_bits (.Regidx 5)).run (stageAt s base (off + 2)) =
        .ok origin (stageAt s base (off + 2)) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ lhsReg
    have rhs : (rX_bits (.Regidx 10)).run (stageAt s base (off + 2)) =
        .ok period (stageAt s base (off + 2)) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x10 _ rhsReg
    let i : Fin 33 := if fallback then 29 else 17
    have step := scalar_equal mapping base origin period s i
    cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
      obtain ⟨_, trace, rfl⟩ := step atPC lhs rhs addGrant.aligned addGrant.compressed addGrant.fetched <;>
      exact trace
  have test : Fetched base added [(atOffset base (off + 2), none, none)] tested := by
    have lhsReg : (stageAt added base (off + 6)).regs.get? .x5 = some sum := by
      simp (disch := decide) only [added, registerAt, setPC, stageAt, read_put_other, read_put]
    have rhsReg : (stageAt added base (off + 6)).regs.get? .x10 = some period := by
      simp (disch := decide) only [added, registerAt, setPC, stageAt, read_put_other, atPeriod]
    have lhs : (rX_bits (.Regidx 5)).run (stageAt added base (off + 6)) =
        .ok sum (stageAt added base (off + 6)) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ lhsReg
    have rhs : (rX_bits (.Regidx 10)).run (stageAt added base (off + 6)) =
        .ok period (stageAt added base (off + 6)) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x10 _ rhsReg
    let i : Fin 16 := if fallback then 14 else 7
    have step := branch_equal mapping base sum period added i
    cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, branchSite, BitVec.add_assoc] at step <;>
      obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) lhs rhs carryGrant.site.aligned carryGrant.destination
        carryGrant.site.compressed carryGrant.stageCompressed carryGrant.noLanding carryGrant.site.fetched <;>
      by_cases h : carry <;>
      simpa [tested, branchAt, takeBranch, h, carry, setPC, stageAt, atOffset, deadlineAddSite] using trace
  have spec : deadline origin period.toNat = (if carry ∨ sum = unset then latest else sum) :=
    deadline_checked origin period
  by_cases overflow : carry
  · let result := registerAt tested base (off + 14) .x5 latest
    have pc : tested.regs.get? .PC = some (atOffset base (off + 12)) := by
      simp [tested, branchAt, overflow, setPC, read_put]
    have clamped := saturate_at mapping base tested fallback pc (carryClamp overflow)
    have saturated : carry ∨ sum = unset := Or.inl overflow
    refine ⟨result, ?_, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [deadlineAddTrace, ← show sum = origin + period from rfl,
        ← show carry = (sum.toNat < period.toNat) from rfl, overflow] using add.append (test.append clamped)
    all_goals
      simp (disch := decide) only [result, tested, added, branchAt, decide_eq_true_eq, overflow, if_true,
        spec, saturated, registerAt, setPC, stageAt, read_put, read_put_other] <;> rfl
  · have makeSentinel : Fetched base tested [(atOffset base (off + 6), none, none)] sentinel := by
      have pc : tested.regs.get? .PC = some (atOffset base (off + 6)) := by
        simp [tested, branchAt, overflow, setPC, read_put]
      have grant := sentinelGrant overflow
      let i : Fin 33 := if fallback then 30 else 18
      have step := scalar_equal mapping base 0 0 tested i
      cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, scalarSite, BitVec.add_assoc] at step <;>
        obtain ⟨_, trace, rfl⟩ := step pc rfl rfl grant.aligned grant.compressed grant.fetched <;>
        exact trace
    have compare : Fetched base sentinel [(atOffset base (off + 8), none, none)] checked := by
      have lhsReg : (stageAt sentinel base (off + 12)).regs.get? .x5 = some sum := by
        simp (disch := decide) only [sentinel, tested, added, branchAt, decide_eq_true_eq, overflow, if_false,
          registerAt, stageAt, setPC, read_put, read_put_other]
      have rhsReg : (stageAt sentinel base (off + 12)).regs.get? .x6 = some unset := by
        simp (disch := decide) only [sentinel, registerAt, stageAt, setPC, read_put, read_put_other]
      have lhs : (rX_bits (.Regidx 5)).run (stageAt sentinel base (off + 12)) =
          .ok sum (stageAt sentinel base (off + 12)) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ lhsReg
      have rhs : (rX_bits (.Regidx 6)).run (stageAt sentinel base (off + 12)) =
          .ok unset (stageAt sentinel base (off + 12)) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ rhsReg
      have grant := compareGrant overflow
      let i : Fin 16 := if fallback then 15 else 8
      have step := branch_equal mapping base sum unset sentinel i
      cases fallback <;> simp only [i, Bool.false_eq_true, if_true, if_false, branchSite, BitVec.add_assoc] at step <;>
        obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) lhs rhs grant.site.aligned grant.destination
          grant.site.compressed grant.stageCompressed grant.noLanding grant.site.fetched <;>
        by_cases h : sum = unset <;>
        simpa [checked, branchAt, takeBranch, h, setPC, stageAt, atOffset, deadlineAddSite] using trace
    have beforeClamp := add.append (test.append (makeSentinel.append compare))
    by_cases full : sum = unset
    · let result := registerAt checked base (off + 14) .x5 latest
      have pc : checked.regs.get? .PC = some (atOffset base (off + 12)) := by
        simp [checked, branchAt, full, setPC, read_put]
      have clamped := saturate_at mapping base checked fallback pc (sentinelClamp overflow full)
      refine ⟨result, ?_, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [deadlineAddTrace, ← show sum = origin + period from rfl,
          ← show carry = (sum.toNat < period.toNat) from rfl, overflow, if_false,
          false_or, if_pos full, List.append_assoc] using beforeClamp.append clamped
      all_goals
        simp (disch := decide) only [result, checked, sentinel, tested, added, branchAt, decide_eq_true_eq,
          overflow, if_false, not_not_intro full, spec, false_or, if_pos full, if_true, registerAt, setPC, stageAt,
          read_put, read_put_other] <;> rfl
    · refine ⟨checked, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [deadlineAddTrace, ← show sum = origin + period from rfl,
          ← show carry = (sum.toNat < period.toNat) from rfl, overflow, if_false,
          false_or, if_neg full, List.append_nil] using beforeClamp
      all_goals
        simp (disch := decide) only [checked, sentinel, tested, added, branchAt, decide_eq_true_eq, overflow,
          if_false, if_pos full, spec, false_or, if_neg full, registerAt, setPC, stageAt, read_put, read_put_other] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
