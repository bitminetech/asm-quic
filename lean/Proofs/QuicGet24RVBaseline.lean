import Expected.QuicGet24RVBaseline
import Proofs.QuicGet24Contract
import Proofs.QuicGet24RISCV64Equal
import Proofs.QuicGet24RISCV64Trace

noncomputable section
namespace Quic.Get24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Contract

private theorem trace (c : Context) : Trace c := by
  constructor
  · change observedPCs c = _
    rw [observed_pcs_from_execution]
    simp [observations, fetches]
  · change observedDataAddresses c = _
    rw [observed_addresses_from_execution]
    rfl

theorem linux_equal : LinuxExpected := by
  unfold LinuxExpected requirementsFor
  apply equal_of_evidence
  · intro _ c _
    exact (call_candidate c).1
  · intro _ c _
    rw [(call_candidate c).1]
    decide
  · exact reference_candidate
  · exact prior_candidate
  · intro _ c _ failure
    exact (failure (call_candidate c).1).elim
  · intro _ c _
    exact ⟨(call_candidate c).1, reference_candidate c⟩
  · intro _ c _
    refine ⟨footprint_from_extents _ _ c.codeExtent c.inputExtent c.outputExtent ?_,
      trace c, frame_candidate c⟩
    intro h
    contradiction
  · exact ⟨call_candidate, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro _ c _
    exact execution_candidate c
  · intro _ c _
    exact trace c
  · exact ⟨reference_candidate, frame_candidate⟩
  · intro _ c _
    exact ⟨trace c, fun _ _ _ same => congrArg _ same⟩
  · decide +kernel

end Quic.Get24.RISCV64
