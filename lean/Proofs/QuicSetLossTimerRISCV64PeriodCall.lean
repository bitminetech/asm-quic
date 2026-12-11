import Expected.QuicSetLossTimerRISCV64PeriodCall
import Proofs.QuicSetLossTimerRISCV64CallEdge
import Proofs.QuicPTOPeriodRISCV64Equal

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem period_call_equal : PeriodCallExpected := by
  intro mapping base s i callee out off pc continuation target stage _ atPC aligned targetAligned
    feature stageFeature noLanding fetch calleeBase calleeTarget calleeEntry
  obtain ⟨_, jump, rfl⟩ := call_edge_equal mapping base s i atPC aligned targetAligned
    feature stageFeature noLanding fetch
  obtain ⟨t, leaf, mem, returned, bound⟩ := Quic.PTOPeriod.RISCV64.equal callee out
  rw [calleeBase] at leaf
  refine ⟨t, ?_, leaf, mem, returned, returned.1.trans (congrArg some calleeTarget), bound⟩
  rw [calleeEntry]
  exact jump

end Quic.SetLossTimer.RISCV64
