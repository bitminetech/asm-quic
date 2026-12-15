import Expected.QuicSetLossTimerRFCRISCV64AntiFinish
import Proofs.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem anti_finish_equal : AntiFinishExpected := by
  intro mapping base candidate s finished pc value grant
  have reg : (stageAt s base 324).regs.get? .x5 = some candidate :=
    (read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans value
  have src : (rX_bits (.Regidx 5)).run (stageAt s base 324) = .ok candidate (stageAt s base 324) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x5 _ reg
  have step := scalar_equal mapping base candidate 0 s 32 pc
  simp only [scalarSite, BitVec.add_assoc] at step
  obtain ⟨_, trace, rfl⟩ := step src rfl grant.aligned grant.compressed grant.fetched
  refine ⟨trace, read_put _ _ _, ?_, ?_, ?_, rfl⟩
  all_goals simp (disch := decide) only [finished, registerAt, setPC, stageAt, read_put_other, read_put]

end Quic.SetLossTimer.RFC9002.RISCV64
