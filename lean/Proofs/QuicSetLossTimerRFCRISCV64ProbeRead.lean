import Expected.QuicSetLossTimerRFCRISCV64ProbeRead
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64DataRead
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem probe_read_equal : ProbeReadExpected := by
  intro mapping base sp conn index s scratchStatus flightStatus scratchMode flightMode
    offset readResult space added addressed address flight loaded atPC atSP atConn scratch scratchGrant
    addGrant copyGrant flightGrant
  have readOffset : Fetched base s [(atOffset base 150, some (sp + 56, 8), none)] readResult := by
    have step := data_read_equal mapping base sp s 3 scratchStatus scratchMode
    simp only [loadSite, loadPointer, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step atPC atSP scratchGrant.fetch.aligned
      scratchGrant.fetch.compressed scratchGrant.noLanding scratchGrant.fetch.fetched
      scratchGrant.effective scratchGrant.mstatus scratchGrant.unprivileged scratchGrant.user
      scratchGrant.translated scratchGrant.ram scratchGrant.aligned
    change Fetched base s [(atOffset base 150, some (sp + 56, 8), none)]
      (registerAt s base 152 .x10 (mappedBytes mapping (sp + 56) 8)) at trace
    rw [scratch] at trace
    exact trace
  have add : Fetched base readResult [(atOffset base 152, none, none)] added := by
    have lhsRegister : (stageAt readResult base 154).regs.get? .x10 = some offset := by
      simp (disch := decide) only [readResult, registerAt, setPC, stageAt, read_put_other, read_put]
    have rhsRegister : (stageAt readResult base 154).regs.get? .x9 = some conn := by
      simp (disch := decide) only [readResult, registerAt, setPC, stageAt, read_put_other, atConn]
    have lhs : (rX_bits (.Regidx 10)).run (stageAt readResult base 154) =
        .ok offset (stageAt readResult base 154) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x10 _ lhsRegister
    have rhs : (rX_bits (.Regidx 9)).run (stageAt readResult base 154) =
        .ok conn (stageAt readResult base 154) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x9 _ rhsRegister
    have step := scalar_equal mapping base offset conn readResult 9
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) lhs rhs addGrant.aligned
      addGrant.compressed addGrant.fetched
    exact trace
  have copy : Fetched base added [(atOffset base 154, none, none)] addressed := by
    have source : (stageAt added base 156).regs.get? .x10 = some space := by
      simp (disch := decide) only [added, registerAt, setPC, stageAt, read_put_other, read_put]
    have src : (rX_bits (.Regidx 10)).run (stageAt added base 156) = .ok space (stageAt added base 156) := by
      simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x10 _ source
    have step := scalar_equal mapping base space 0 added 10
    simp only [scalarSite, BitVec.add_assoc] at step
    obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) src rfl copyGrant.aligned copyGrant.compressed copyGrant.fetched
    exact trace
  have readFlight : Fetched base addressed [(atOffset base 156, some (address, 8), none)] loaded := by
    have nextEq : (base + BitVec.ofNat 64 156) + BitVec.ofNat 64 4 = atOffset base 160 := by
      rw [BitVec.add_assoc]
      rfl
    have step := data_read_equal mapping base space addressed 4 flightStatus flightMode
    simp only [loadSite, loadPointer] at step
    rw [nextEq] at step
    have pointer : addressed.regs.get? .x20 = some space := by
      simp (disch := decide) only [addressed, registerAt, setPC, read_put_other, read_put]
    obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) pointer
      flightGrant.fetch.aligned flightGrant.fetch.compressed flightGrant.noLanding
      flightGrant.fetch.fetched flightGrant.effective flightGrant.mstatus
      flightGrant.unprivileged flightGrant.user flightGrant.translated flightGrant.ram flightGrant.aligned
    exact trace
  refine ⟨readOffset.append (add.append (copy.append readFlight)), read_put _ _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp (disch := decide) only [loaded, addressed, added, readResult, registerAt,
    setPC, stageAt, read_put, read_put_other, atSP, atConn]

end Quic.SetLossTimer.RFC9002.RISCV64
