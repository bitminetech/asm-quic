import Expected.QuicSetLossTimerRFCRISCV64ProbeGate
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64Branch
import Proofs.QuicSetLossTimerRFCRISCV64DataRead
import Proofs.QuicSetLossTimerRFCRISCV64Mask
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private theorem testZero (mapping : LinuxMapping) (base value : Word) (s : RAMMachine)
    (flags : Bool) :
    let off : Nat := if flags then 178 else 160
    s.regs.get? .PC = some (atOffset base off) → s.regs.get? .x5 = some value →
    BranchGrant mapping base s off 228 →
    Fetched base s [(atOffset base off, none, none)]
      (branchAt s base (off + 4) 228 (decide (value = 0))) := by
  intro off pc reg grant
  have atStage : (stageAt s base (off + 4)).regs.get? .x5 = some value :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans reg
  have src : (rX_bits (.Regidx 5)).run (stageAt s base (off + 4)) = .ok value (stageAt s base (off + 4)) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ atStage
  let i : Fin 16 := if flags then 6 else 4
  have step := branch_equal mapping base value 0 s i
  cases flags <;> simp only [i, Bool.false_eq_true, if_true, if_false, branchSite, BitVec.add_assoc] at step <;>
    obtain ⟨_, trace, rfl⟩ := step pc src rfl grant.site.aligned grant.destination
      grant.site.compressed grant.stageCompressed grant.noLanding grant.site.fetched <;>
    by_cases h : value = 0#64 <;>
    simpa [branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace

theorem probe_gate_equal : ProbeGateExpected := by
  intro mapping base sp conn index flight s flagsStatus flagsMode flags rejected flightTest appConst appTest
    flagRead flagMask pc atFlight atIndex atSP atConn testFlight appValue testApp readFlags maskFlags testFlags
  have tested := testZero mapping base flight s false pc atFlight testFlight
  by_cases empty : flight = 0#64
  · have emptyWord : flight = (0 : Word) := empty
    have deny : rejected := Or.inl emptyWord
    have taken : decide (flight = (0 : Word)) = true := decide_eq_true emptyWord
    refine ⟨flightTest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [probeGateTrace, if_pos emptyWord, List.append_nil] using tested
    all_goals simp (disch := decide) only [flightTest, branchAt, taken, deny, if_true, setPC, stageAt,
      read_put, read_put_other, atSP, atConn, atIndex] <;> rfl
  · have nonempty : flight ≠ (0 : Word) := empty
    have untaken : decide (flight = (0 : Word)) = false := decide_eq_false nonempty
    have loadApp : Fetched base flightTest [(atOffset base 164, none, none)] appConst := by
      have grant := appValue nonempty
      have nextPC : flightTest.regs.get? .PC = some (atOffset base 164) := by
        simp only [flightTest, branchAt, untaken, Bool.false_eq_true, if_false, setPC, read_put]
      have step := scalar_equal mapping base 0 0 flightTest 11 nextPC
      simp only [scalarSite, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ := step rfl rfl grant.aligned grant.compressed grant.fetched
      exact trace
    have appBranch : Fetched base appConst [(atOffset base 166, none, none)] appTest := by
      have l : (stageAt appConst base 170).regs.get? .x18 = some index := by
        simp (disch := decide) only [appConst, flightTest, branchAt, untaken, Bool.false_eq_true, if_false,
          registerAt, setPC, stageAt, read_put_other, atIndex]
      have r : (stageAt appConst base 170).regs.get? .x6 = some 2 := by
        simp (disch := decide) only [appConst, registerAt, setPC, stageAt, read_put_other, read_put]
      have lhs : (rX_bits (.Regidx 18)).run (stageAt appConst base 170) = .ok index (stageAt appConst base 170) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x18 _ l
      have rhs : (rX_bits (.Regidx 6)).run (stageAt appConst base 170) = .ok 2 (stageAt appConst base 170) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ r
      have grant := testApp nonempty
      have step := branch_equal mapping base index 2 appConst 5 (read_put _ _ _)
      simp only [branchSite, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ := step lhs rhs grant.site.aligned grant.destination grant.site.compressed
        grant.stageCompressed grant.noLanding grant.site.fetched
      by_cases h : index = 2#64 <;>
        simpa [appTest, branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace
    have initial := tested.append (loadApp.append appBranch)
    by_cases application : index = 2#64
    · have app : index = (2 : Word) := application
      have appNotTaken : decide (index ≠ (2 : Word)) = false := decide_eq_false (fun h => h app)
      have flagReadRun : Fetched base appTest [(atOffset base 170, some (conn + 72, 8), none)] flagRead := by
        have grant := readFlags nonempty app
        have nextPC : appTest.regs.get? .PC = some (atOffset base 170) := by
          simp only [appTest, branchAt, appNotTaken, Bool.false_eq_true, if_false, setPC, read_put]
        have savedConn : appTest.regs.get? .x9 = some conn := by
          simp (disch := decide) only [appTest, appConst, flightTest, branchAt, appNotTaken, untaken,
            Bool.false_eq_true, if_false, registerAt, setPC, stageAt, read_put_other, atConn]
        have step := data_read_equal mapping base conn appTest 5 flagsStatus flagsMode
        simp only [loadSite, loadPointer, BitVec.add_assoc] at step
        obtain ⟨_, trace, rfl⟩ := step nextPC savedConn grant.fetch.aligned grant.fetch.compressed
          grant.noLanding grant.fetch.fetched grant.effective grant.mstatus grant.unprivileged grant.user
          grant.translated grant.ram grant.aligned
        exact trace
      have masked : Fetched base flagRead [(atOffset base 174, none, none)] flagMask := by
        have grant := maskFlags nonempty app
        have src : flagRead.regs.get? .x5 = some flags := by
          simp (disch := decide) only [flagRead, registerAt, setPC, read_put_other, read_put]
        obtain ⟨_, trace, rfl⟩ := mask_equal mapping base flags flagRead false (read_put _ _ _) src
          grant.site.aligned grant.site.compressed grant.noLanding grant.site.fetched
        exact trace
      let final := branchAt flagMask base 182 228 (decide (flags &&& 8 = 0))
      have src : flagMask.regs.get? .x5 = some (flags &&& 8) := by
        simp (disch := decide) only [flagMask, registerAt, setPC, read_put_other, read_put]
      have last := testZero mapping base (flags &&& 8) flagMask true (read_put _ _ _) src
        (testFlags nonempty app)
      have blockedIff : rejected ↔ flags &&& 8 = (0 : Word) :=
        ⟨fun h => h.elim (fun impossible => (nonempty impossible).elim) And.right,
          fun h => Or.inr ⟨app, h⟩⟩
      refine ⟨final, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [probeGateTrace, empty, application, List.append_assoc] using
          initial.append (flagReadRun.append (masked.append last))
      all_goals
        by_cases blocked : flags &&& 8 = (0 : Word) <;>
        simp (disch := decide) only [final, blockedIff, flagMask, flagRead, appTest, appConst, flightTest,
          branchAt, appNotTaken, untaken, Bool.false_eq_true, decide_eq_true_eq, blocked, if_true, if_false, stageAt, registerAt, setPC, read_put, read_put_other,
          atSP, atConn, atIndex] <;> rfl
    · have notApp : index ≠ (2 : Word) := application
      have appTaken : decide (index ≠ (2 : Word)) = true := decide_eq_true notApp
      have allow : ¬rejected := fun h => h.elim nonempty (fun both => notApp both.1)
      refine ⟨appTest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [probeGateTrace, empty, application] using initial
      all_goals
        simp (disch := decide) only [appTest, appConst, flightTest, branchAt, untaken, appTaken, allow,
          Bool.false_eq_true, if_false, if_true, stageAt, registerAt, setPC, read_put, read_put_other,
          atSP, atConn, atIndex] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
