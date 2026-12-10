import Expected.QuicVput2RVBaseline
import Proofs.QuicVput2Contract
import Proofs.QuicVput2RISCV64Equal

noncomputable section
namespace Quic.Vput2.RISCV64Entry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Vput2.RISCV64 Quic.Put24.Contract Contract

private theorem projection : All Projected := by
  intro load c stack entry
  change modeledPCs c = _ ∧ modeledDataAddresses c = _
  exact ⟨modeled_pcs_from_entry c, modeled_data_addresses_from_entry c⟩

private theorem exactEffect : ExactEffect := by
  intro c
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem linux_equal : LinuxExpected := by
  unfold LinuxExpected requirementsFor
  apply equal_of_evidence
  · exact direct_target_after_slide _
  · exact equal.referenceStatus
  · intro load c stack entry
    rw [(equal.referenceStatus c).1]
    decide
  · exact equal.referenceOutput
  · exact equal.priorContentsIndependent
  · intro load c stack entry failure
    exact (failure (equal.referenceStatus c).1).elim
  · exact ⟨equal.referenceOutput, equal.referenceStatus⟩
  · refine ⟨equal.memoryBounds, ?_⟩
    intro load c stack entry
    exact Quic.Vput2.Contract.footprint_from_extents _ _ entry.textExtent c.entry.inputRegion c.entry.outputRegion
      (by intro impossible; contradiction)
  · refine ⟨equal.callingConvention, exactEffect, ?_⟩
    intro load c stack entry
    exact (equal.callingConvention c).2.1.trans (congrArg some entry.continuation)
  · exact equal.terminationAndBounds
  · exact ⟨projection, equal.publicControlAndAddresses⟩
  · exact ⟨equal.referenceOutput, equal.memoryBounds⟩
  · intro load c stack entry
    exact ⟨projection load c stack entry, fun _ _ _ _ same => congrArg _ same⟩
  · exact ⟨exactEffect, equal.timingModel⟩

end Quic.Vput2.RISCV64Entry
