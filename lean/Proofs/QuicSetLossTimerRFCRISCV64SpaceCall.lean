import Expected.QuicSetLossTimerRFCRISCV64SpaceCall
import Proofs.QuicSetLossTimerRFCRISCV64CallEdge
import Proofs.QuicSpaceRV

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered Quic.Put24.Contract

theorem space_call_equal : SpaceCallExpected := by
  intro mapping base s i load leaf off pc continuation target stage _ atPC aligned targetAligned
    feature stageFeature noLanding fetch _ call leafState entry
  obtain ⟨_, jump, rfl⟩ := call_edge_equal mapping base s i atPC aligned targetAligned
    feature stageFeature noLanding fetch
  have verified := Quic.Space.RISCV64.linux_equal
  have execution : Quic.Space.RISCV64.registered.Execution := verified.terminationAndBounds
  obtain ⟨t, fetched⟩ := execution.1 load leaf entry
  have out := verified.referenceOutput load leaf _ t entry fetched
  have returned := verified.callingConvention.2 load leaf _ t entry fetched
  have status := verified.referenceStatus load leaf _ t entry fetched
  have returnedPC : t.machine.regs.get? .PC = some (load.actualCall + 4) := returned.1
  refine ⟨t, ?_, fetched, out, returned, status, ?_⟩
  · rw [leafState]
    exact jump
  · rw [call] at returnedPC
    exact returnedPC

end Quic.SetLossTimer.RFC9002.RISCV64
