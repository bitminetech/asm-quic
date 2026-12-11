import Expected.QuicSetLossTimerRISCV64LossGate
import Proofs.QuicSetLossTimerRISCV64Scalar
import Proofs.QuicSetLossTimerRISCV64Branch
import Proofs.QuicSetLossTimerRISCV64DataRead
import Proofs.QuicSetLossTimerRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem loss_gate_equal : LossGateExpected := by
  intro mapping base sp conn loss s status mode state compared ranLossGate readState limit ranStateGate
    atPC atSP atConn atLoss defineUnset gate1 stateRead defineLimit gate2 init
  have loadUnset : Fetched base s [(atOffset base 54, none, none)] compared := by
    have step := scalar_equal mapping base 0 0 s 5 atPC
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step rfl rfl defineUnset.aligned defineUnset.compressed defineUnset.fetched
    exact trace
  have firstBranch : Fetched base compared [(atOffset base 56, none, none)] ranLossGate := by
    have cmp : (stageAt compared base 60).regs.get? .x19 = some loss := by
      simp (disch := decide) only [compared, registerAt, setPC, stageAt, read_put_other, atLoss]
    have sentinel : (stageAt compared base 60).regs.get? .x5 = some unset := by
      simp (disch := decide) only [compared, registerAt, setPC, stageAt, read_put_other, read_put]
    have lhs : (rX_bits (.Regidx 19)).run (stageAt compared base 60) =
        .ok loss (stageAt compared base 60) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x19 _ cmp
    have rhs : (rX_bits (.Regidx 5)).run (stageAt compared base 60) =
        .ok unset (stageAt compared base 60) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ sentinel
    have step := branch_equal mapping base loss unset compared 2 (read_put _ _ _)
    simp only [branchSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step lhs rhs gate1.site.aligned gate1.destination gate1.site.compressed
      gate1.stageCompressed gate1.noLanding gate1.site.fetched
    by_cases h : loss = unset
    · simpa [ranLossGate, branchAt, takeBranch, h, stageAt, setPC, atOffset] using trace
    · simpa [ranLossGate, branchAt, takeBranch, h, stageAt, setPC, atOffset] using trace
  by_cases lossSet : loss ≠ unset
  · have taken : decide (loss ≠ unset) = true := decide_eq_true lossSet
    have jump : loss ≠ unset ∨ 3 ≤ state.toNat := Or.inl lossSet
    refine ⟨ranLossGate, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [lossGateTrace, lossSet] using loadUnset.append firstBranch
    · simp only [jump, if_true, ranLossGate, branchAt, taken, setPC, read_put]
    · simp (disch := decide) only [ranLossGate, compared, branchAt, taken, if_true, registerAt,
        stageAt, setPC, read_put_other, atSP]
    · simp (disch := decide) only [ranLossGate, compared, branchAt, taken, if_true, registerAt,
        stageAt, setPC, read_put_other, atConn]
    · simp (disch := decide) only [ranLossGate, compared, branchAt, taken, if_true, registerAt,
        stageAt, setPC, read_put_other, atLoss]
    · exact fun h _ => (lossSet h).elim
    · simp [ranLossGate, compared, branchAt, taken, registerAt, stageAt, setPC, put]
  · have lossUnset : loss = unset := Classical.byContradiction lossSet
    have readConnState : Fetched base ranLossGate [(atOffset base 60, some (conn + 8, 8), none)] readState := by
      have grant := stateRead lossUnset
      have ptr : ranLossGate.regs.get? .x9 = some conn := by
        simp (disch := decide) only [ranLossGate, compared, branchAt, lossSet, decide_eq_true_eq,
          Bool.false_eq_true, if_false, registerAt, stageAt, setPC, read_put_other, atConn]
      have pc : ranLossGate.regs.get? .PC = some (atOffset base 60) := by
        simp only [ranLossGate, branchAt, lossSet, decide_eq_true_eq, Bool.false_eq_true, if_false, setPC, read_put]
      have step := data_read_equal mapping base conn ranLossGate 2 status mode
      simp only [loadSite, loadPointer, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ := step pc ptr grant.fetch.aligned grant.fetch.compressed
        grant.noLanding grant.fetch.fetched grant.effective grant.mstatus grant.unprivileged grant.user
        grant.translated grant.ram grant.aligned
      exact trace
    have loadLimit : Fetched base readState [(atOffset base 64, none, none)] limit := by
      have grant := defineLimit lossUnset
      have step := scalar_equal mapping base 0 0 readState 6 (read_put _ _ _)
      simp only [scalarSite, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ := step rfl rfl grant.aligned grant.compressed grant.fetched
      exact trace
    have secondBranch : Fetched base limit [(atOffset base 66, none, none)] ranStateGate := by
      have grant := gate2 lossUnset
      have cmp : (stageAt limit base 70).regs.get? .x5 = some state := by
        simp (disch := decide) only [limit, readState, registerAt, setPC, stageAt, read_put_other, read_put]
      have threshold : (stageAt limit base 70).regs.get? .x6 = some 3 := by
        simp (disch := decide) only [limit, registerAt, setPC, stageAt, read_put_other, read_put]
      have lhs : (rX_bits (.Regidx 5)).run (stageAt limit base 70) =
          .ok state (stageAt limit base 70) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ cmp
      have rhs : (rX_bits (.Regidx 6)).run (stageAt limit base 70) =
          .ok 3 (stageAt limit base 70) := by
        simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x6 _ threshold
      have step := branch_equal mapping base state 3 limit 3 (read_put _ _ _)
      simp only [branchSite, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ := step lhs rhs grant.site.aligned grant.destination grant.site.compressed
        grant.stageCompressed grant.noLanding grant.site.fetched
      by_cases h : 3 ≤ state.toNat <;>
        simpa [ranStateGate, branchAt, takeBranch, h, setPC, stageAt, atOffset] using trace
    have common := loadUnset.append (firstBranch.append (readConnState.append (loadLimit.append secondBranch)))
    by_cases closing : 3 ≤ state.toNat
    · refine ⟨ranStateGate, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [lossGateTrace, lossSet, closing] using common
      · simp [ranStateGate, branchAt, closing, setPC, read_put, lossSet]
      · simp (disch := decide) only [ranStateGate, limit, readState, ranLossGate, compared, branchAt,
          closing, lossSet, decide_eq_true_eq, decide_eq_true_eq, Bool.false_eq_true, if_true, if_false,
          registerAt, setPC, stageAt, read_put_other, atSP]
      · simp (disch := decide) only [ranStateGate, limit, readState, ranLossGate, compared, branchAt,
          closing, lossSet, decide_eq_true_eq, decide_eq_true_eq, Bool.false_eq_true, if_true, if_false,
          registerAt, setPC, stageAt, read_put_other, atConn]
      · simp (disch := decide) only [ranStateGate, limit, readState, ranLossGate, compared, branchAt,
          closing, lossSet, decide_eq_true_eq, decide_eq_true_eq, Bool.false_eq_true, if_true, if_false,
          registerAt, setPC, stageAt, read_put_other, atLoss]
      · omega
      · simp [ranStateGate, limit, readState, ranLossGate, compared, branchAt, closing, lossSet,
          registerAt, setPC, stageAt, put]
    · have openState : state.toNat < 3 := by omega
      let reset := registerAt ranStateGate base 72 .x18 0
      have resetRun : Fetched base ranStateGate [(atOffset base 70, none, none)] reset := by
        have grant := init lossUnset openState
        have pc : ranStateGate.regs.get? .PC = some (atOffset base 70) := by
          simp [ranStateGate, branchAt, closing, setPC, read_put]
        have step := scalar_equal mapping base 0 0 ranStateGate 7 pc
        simp only [scalarSite, BitVec.add_assoc] at step
        obtain ⟨_, trace, rfl⟩ := step rfl rfl grant.aligned grant.compressed grant.fetched
        exact trace
      refine ⟨reset, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [lossGateTrace, lossSet, closing] using common.append resetRun
      · simp [reset, registerAt, setPC, read_put, lossSet, closing]
      · simp (disch := decide) only [reset, ranStateGate, limit, readState, ranLossGate, compared, branchAt,
          closing, lossSet, decide_eq_true_eq, decide_eq_true_eq, Bool.false_eq_true, if_false, registerAt, setPC, stageAt,
          read_put_other, atSP]
      · simp (disch := decide) only [reset, ranStateGate, limit, readState, ranLossGate, compared, branchAt,
          closing, lossSet, decide_eq_true_eq, decide_eq_true_eq, Bool.false_eq_true, if_false, registerAt, setPC, stageAt,
          read_put_other, atConn]
      · simp (disch := decide) only [reset, ranStateGate, limit, readState, ranLossGate, compared, branchAt,
          closing, lossSet, decide_eq_true_eq, decide_eq_true_eq, Bool.false_eq_true, if_false, registerAt, setPC, stageAt,
          read_put_other, atLoss]
      · intro _ _
        simp (disch := decide) only [reset, registerAt, setPC, read_put_other, read_put]
      · simp [reset, ranStateGate, limit, readState, ranLossGate, compared, branchAt, closing, lossSet,
          registerAt, setPC, stageAt, put]

end Quic.SetLossTimer.RISCV64
