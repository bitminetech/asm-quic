import Expected.QuicSetLossTimerRFCRISCV64CreditPrefix
import Proofs.QuicSetLossTimerRFCRISCV64CreditSteps
import Proofs.QuicSetLossTimerRFCRISCV64CreditMask
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem validationMask (w : BitVec 64) : w &&& 32 ≠ 0 ↔ w.getLsbD 5 = true := by
  have bit (v : BitVec 64) : v &&& 32 = 0 ↔ v.getLsbD 5 = false := by
    constructor
    · intro h
      have atBit := congrArg (fun w : BitVec 64 => w.getLsbD 5) h
      simpa using atBit
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have mask : (BitVec.ofNat 64 (2^5)).getLsbD j = decide (5 = j) := by
        rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
        simp [hj]
      change (v &&& BitVec.ofNat 64 (2^5)).getLsbD j = _
      rw [BitVec.getLsbD_and, mask]
      by_cases e : 5 = j
      · subst j; simpa using h
      · simp [e]
  exact (not_congr (bit w)).trans (by simp)

theorem credit_prefix_equal : CreditPrefixExpected := by
  intro mapping base conn roleStatus flagsStatus roleMode flagsMode s role flags roleRead roleGate
    flagsRead masked gate t pc atConn grantRole checkRole grantFlags grantMask checkFlags
  have readRole : Fetched base s [(atOffset base 70, some (conn + 16, 8), none)] roleRead :=
    credit_steps_equal.1 mapping base conn roleStatus roleMode s 0 pc atConn grantRole
  have roleReg : (stageAt roleRead base 78).regs.get? .x5 = some role := by
    simp (disch := decide) only [roleRead, registerAt, stageAt, setPC, read_put_other, read_put]
  have roleSource : (rX_bits (.Regidx 5)).run (stageAt roleRead base 78) =
      .ok role (stageAt roleRead base 78) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ roleReg
  have roleBranch := credit_steps_equal.2 mapping base role 0 roleRead 0 (read_put _ _ _) roleSource rfl checkRole
  have roleDecision : (role == 0) = decide (role = 0) := by
    exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans decide_eq_true_iff.symm)
  have first : Fetched base s _ roleGate := readRole.append (by
    simpa only [roleGate, creditBranchSite, takeBranch, roleDecision] using roleBranch)
  by_cases client : role = 0
  · have taken := decide_eq_true client
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [creditPrefixTrace, t, if_pos client, List.append_nil] using first
    all_goals simp (disch := decide) only [t, roleGate, roleRead, branchAt, taken, if_true,
      if_pos client, if_pos (Or.inl client), registerAt, stageAt, setPC, read_put_other, read_put, atConn] <;> rfl
  · have untaken := decide_eq_false client
    have flagsPC : roleGate.regs.get? .PC = some (atOffset base 78) := by
      simp only [roleGate, branchAt, untaken, Bool.false_eq_true, if_false, setPC, read_put]
    have flagsPtr : roleGate.regs.get? .x9 = some conn := by
      simp (disch := decide) only [roleGate, branchAt, untaken, Bool.false_eq_true, if_false,
        roleRead, registerAt, stageAt, setPC, read_put_other, atConn]
    have readFlags : Fetched base roleGate [(atOffset base 78, some (conn + 72, 8), none)] flagsRead :=
      credit_steps_equal.1 mapping base conn flagsStatus flagsMode roleGate 1 flagsPC flagsPtr (grantFlags client)
    have value : flagsRead.regs.get? .x5 = some flags := by
      simp (disch := decide) only [flagsRead, registerAt, stageAt, setPC, read_put_other, read_put]
    have access := grantMask client
    obtain ⟨_, andRun, rfl⟩ := credit_mask_equal mapping base flags flagsRead (read_put _ _ _) value
      access.site.aligned access.site.compressed access.noLanding access.site.fetched
    have maskReg : (stageAt masked base 90).regs.get? .x5 = some (flags &&& 32) := by
      simp (disch := decide) only [masked, registerAt, stageAt, setPC, read_put_other, read_put]
    have maskSource : (rX_bits (.Regidx 5)).run (stageAt masked base 90) =
        .ok (flags &&& 32) (stageAt masked base 90) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ maskReg
    have flagBranch := credit_steps_equal.2 mapping base (flags &&& 32) 0 masked 1 (read_put _ _ _)
      maskSource rfl (checkFlags client)
    have flagDecision : (flags &&& 32 != 0) = decide (flags &&& 32 ≠ 0) := by
      by_cases h : flags &&& (32 : Word) = 0
      · rw [h]; rfl
      · have v : (flags &&& (32 : Word) != 0) = true := bne_iff_ne.mpr h
        rw [v, decide_eq_true h]
    have maskBit : flags &&& (32 : Word) ≠ 0 ↔ flags.getLsbD 5 = true := validationMask flags
    have final : Fetched base masked [(atOffset base 86, none, none)] gate := by
      simpa only [gate, creditBranchSite, takeBranch, flagDecision] using flagBranch
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [creditPrefixTrace, t, if_neg client, List.append_assoc] using
        first.append (readFlags.append (andRun.append final))
    all_goals
      by_cases h : flags &&& (32 : Word) ≠ 0
      · have yes := decide_eq_true h
        have target : role = 0 ∨ flags.getLsbD 5 = true := Or.inr (maskBit.mp h)
        simp (disch := decide) only [t, gate, flagsRead, masked, roleGate, roleRead, branchAt,
          untaken, yes, Bool.false_eq_true, if_false, if_true, if_neg client, if_pos target,
          registerAt, stageAt, setPC, read_put_other, read_put, atConn] <;> rfl
      · have no := decide_eq_false h
        have target : ¬ (role = 0 ∨ flags.getLsbD 5 = true) := fun test => test.elim client (fun b => h (maskBit.mpr b))
        simp (disch := decide) only [t, gate, flagsRead, masked, roleGate, roleRead, branchAt,
          untaken, no, Bool.false_eq_true, if_false, if_neg client, if_neg target,
          registerAt, stageAt, setPC, read_put_other, read_put, atConn] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
