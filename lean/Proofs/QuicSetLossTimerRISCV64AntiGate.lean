import Expected.QuicSetLossTimerRISCV64AntiGate
import Proofs.QuicSetLossTimerRISCV64Scalar
import Proofs.QuicSetLossTimerRISCV64Branch
import Proofs.QuicSetLossTimerRISCV64DataRead
import Proofs.QuicSetLossTimerRISCV64Mask
import Proofs.QuicSetLossTimerRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem skipNonzero (mapping : LinuxMapping) (base value : Word) (s : RAMMachine) (flags : Bool) :
    let off : Nat := if flags then 192 else 180
    s.regs.get? .PC = some (atOffset base off) → s.regs.get? .x5 = some value →
    BranchGrant mapping base s off 240 →
    Fetched base s [(atOffset base off, none, none)]
      (branchAt s base (off + 4) 240 (decide (value ≠ 0))) := by
  intro off pc reg grant
  have atStage : (stageAt s base (off + 4)).regs.get? .x5 = some value :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans reg
  have src : (rX_bits (.Regidx 5)).run (stageAt s base (off + 4)) = .ok value (stageAt s base (off + 4)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ atStage
  let i : Fin 16 := if flags then 13 else 12
  have step := branch_equal mapping base value 0 s i
  cases flags <;> simp only [i, Bool.false_eq_true, if_true, if_false, branchSite, BitVec.add_assoc] at step <;>
    obtain ⟨_, trace, rfl⟩ := step pc src rfl grant.site.aligned grant.destination
      grant.site.compressed grant.stageCompressed grant.noLanding grant.site.fetched <;>
    by_cases h : value = 0#64 <;>
    simpa [branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace

private theorem readConnField (mapping : LinuxMapping) (base conn status : Word) (s : RAMMachine)
    (mode : SATPMode) (flags : Bool) :
    let off : Nat := if flags then 184 else 176
    let address := conn + (if flags then 72 else 16)
    s.regs.get? .PC = some (atOffset base off) → s.regs.get? .x9 = some conn →
    ReadGrant mapping base s off (off + 4) address status mode →
    Fetched base s [(atOffset base off, some (address, 8), none)]
      (registerAt s base (off + 4) .x5 (mappedBytes mapping address 8)) := by
  intro off address pc pointer grant
  let i : Fin 13 := if flags then 9 else 8
  have step := data_read_equal mapping base conn s i status mode
  cases flags <;> simp only [i, Bool.false_eq_true, if_true, if_false, loadSite, loadPointer, BitVec.add_assoc] at step <;>
    obtain ⟨_, trace, rfl⟩ := step pc pointer grant.fetch.aligned grant.fetch.compressed grant.noLanding
      grant.fetch.fetched grant.effective grant.mstatus grant.unprivileged grant.user grant.translated
      grant.ram grant.aligned <;>
    exact trace

theorem anti_gate_equal : AntiGateExpected := by
  intro mapping base sp conn previous s roleStatus flagStatus roleMode flagMode role flags denied
    sentinel afterPrevious roleRead afterRole flagRead flagMask atPC atSP atConn atPrevious
    makeSentinel checkPrevious getRole checkRole getFlags maskFlags checkFlags
  have init : Fetched base s [(atOffset base 170, none, none)] sentinel := by
    have step := scalar_equal mapping base 0 0 s 23 atPC
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step rfl rfl makeSentinel.aligned makeSentinel.compressed makeSentinel.fetched
    exact trace
  have lookPrevious : Fetched base sentinel [(atOffset base 172, none, none)] afterPrevious := by
    have l : (stageAt sentinel base 176).regs.get? .x19 = some previous := by
      simp (disch := decide) only [sentinel, registerAt, setPC, stageAt, read_put_other, atPrevious]
    have r : (stageAt sentinel base 176).regs.get? .x5 = some unset := by
      simp (disch := decide) only [sentinel, registerAt, setPC, stageAt, read_put_other, read_put]
    have lhs : (rX_bits (.Regidx 19)).run (stageAt sentinel base 176) = .ok previous (stageAt sentinel base 176) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x19 _ l
    have rhs : (rX_bits (.Regidx 5)).run (stageAt sentinel base 176) = .ok unset (stageAt sentinel base 176) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ r
    have step := branch_equal mapping base previous unset sentinel 11 (read_put _ _ _)
    simp only [branchSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step lhs rhs checkPrevious.site.aligned checkPrevious.destination
      checkPrevious.site.compressed checkPrevious.stageCompressed checkPrevious.noLanding checkPrevious.site.fetched
    by_cases h : previous = unset <;>
      simpa [afterPrevious, branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace
  have first := init.append lookPrevious
  by_cases armed : previous ≠ unset
  · have deniedByLoss : denied := Or.inl armed
    have taken := decide_eq_true armed
    refine ⟨afterPrevious, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [antiGateTrace, armed] using first
    all_goals simp (disch := decide) only [afterPrevious, sentinel, branchAt, taken, deniedByLoss,
      if_true, registerAt, setPC, stageAt, read_put, read_put_other, atSP, atConn, atPrevious] <;> rfl
  · have unarmed : previous = unset := Classical.byContradiction armed
    have lossUntaken : decide (previous ≠ unset) = false := decide_eq_false armed
    have rolePC : afterPrevious.regs.get? .PC = some (atOffset base 176) := by
      simp only [afterPrevious, branchAt, lossUntaken, Bool.false_eq_true, if_false, setPC, read_put]
    have connSaved : afterPrevious.regs.get? .x9 = some conn := by
      simp (disch := decide) only [afterPrevious, sentinel, branchAt, lossUntaken, Bool.false_eq_true,
        if_false, registerAt, setPC, stageAt, read_put_other, atConn]
    have readRole : Fetched base afterPrevious [(atOffset base 176, some (conn + 16, 8), none)] roleRead :=
      readConnField mapping base conn roleStatus afterPrevious roleMode false rolePC connSaved (getRole unarmed)
    have roleReg : roleRead.regs.get? .x5 = some role := by
      simp (disch := decide) only [roleRead, registerAt, setPC, read_put_other, read_put]
    have testedRole := skipNonzero mapping base role roleRead false (read_put _ _ _) roleReg (checkRole unarmed)
    have initial := first.append (readRole.append testedRole)
    by_cases server : role ≠ 0#64
    · have blocked : role ≠ (0 : Word) := server
      have taken : decide (role ≠ (0 : Word)) = true := decide_eq_true blocked
      have deniedByRole : denied := Or.inr (Or.inl blocked)
      refine ⟨afterRole, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [antiGateTrace, if_neg armed, if_pos blocked, List.append_nil, List.append_assoc] using initial
      all_goals simp (disch := decide) only [afterRole, roleRead, afterPrevious, sentinel, branchAt,
        taken, lossUntaken, deniedByRole, Bool.false_eq_true, if_true, if_false, registerAt, setPC,
        stageAt, read_put, read_put_other, atSP, atConn, atPrevious] <;> rfl
    · have client : role = (0 : Word) := Classical.byContradiction server
      have clientBranch : ¬role ≠ (0 : Word) := server
      have roleUntaken : decide (role ≠ (0 : Word)) = false := decide_eq_false server
      have flagPC : afterRole.regs.get? .PC = some (atOffset base 184) := by
        simp only [afterRole, branchAt, roleUntaken, Bool.false_eq_true, if_false, setPC, read_put]
      have connAgain : afterRole.regs.get? .x9 = some conn := by
        simp (disch := decide) only [afterRole, roleRead, branchAt, roleUntaken, Bool.false_eq_true,
          if_false, registerAt, setPC, stageAt, read_put_other, connSaved]
      have readFlags : Fetched base afterRole [(atOffset base 184, some (conn + 72, 8), none)] flagRead :=
        readConnField mapping base conn flagStatus afterRole flagMode true flagPC connAgain (getFlags unarmed client)
      have masked : Fetched base flagRead [(atOffset base 188, none, none)] flagMask := by
        have grant := maskFlags unarmed client
        have src : flagRead.regs.get? .x5 = some flags := by
          simp (disch := decide) only [flagRead, registerAt, setPC, read_put_other, read_put]
        obtain ⟨_, trace, rfl⟩ := mask_equal mapping base flags flagRead true (read_put _ _ _) src
          grant.site.aligned grant.site.compressed grant.noLanding grant.site.fetched
        exact trace
      let final := branchAt flagMask base 196 240 (decide (flags &&& 8 ≠ 0))
      have flagReg : flagMask.regs.get? .x5 = some (flags &&& 8) := by
        simp (disch := decide) only [flagMask, registerAt, setPC, read_put_other, read_put]
      have testedFlags := skipNonzero mapping base (flags &&& 8) flagMask true (read_put _ _ _) flagReg
        (checkFlags unarmed client)
      have confirmIff : denied ↔ flags &&& 8 ≠ (0 : Word) :=
        ⟨fun h => h.elim (fun skipped => (armed skipped).elim)
          (fun rem => rem.elim (fun skipped => (server skipped).elim) id),
          fun h => Or.inr (Or.inr h)⟩
      refine ⟨final, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [antiGateTrace, if_neg armed, if_neg clientBranch, List.append_assoc] using
          initial.append (readFlags.append (masked.append testedFlags))
      all_goals
        by_cases confirmed : flags &&& 8 ≠ (0 : Word)
        · have jump : denied := confirmIff.mpr confirmed
          have taken : decide (flags &&& 8 ≠ (0 : Word)) = true := decide_eq_true confirmed
          simp (disch := decide) only [final, flagMask, flagRead, afterRole, roleRead, afterPrevious, sentinel,
            branchAt, taken, if_pos jump, roleUntaken, lossUntaken, Bool.false_eq_true, if_true, if_false,
            registerAt, setPC, stageAt, read_put, read_put_other, atSP, atConn, atPrevious] <;> rfl
        · have fallthrough : ¬denied := fun h => confirmed (confirmIff.mp h)
          have untaken : decide (flags &&& 8 ≠ (0 : Word)) = false := decide_eq_false confirmed
          simp (disch := decide) only [final, flagMask, flagRead, afterRole, roleRead, afterPrevious, sentinel,
            branchAt, untaken, if_neg fallthrough, roleUntaken, lossUntaken, Bool.false_eq_true, if_false,
            registerAt, setPC, stageAt, read_put, read_put_other, atSP, atConn, atPrevious] <;> rfl

end Quic.SetLossTimer.RISCV64
