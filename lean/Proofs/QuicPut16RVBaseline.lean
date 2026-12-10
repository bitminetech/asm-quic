import Expected.QuicPut16RVBaseline
import Proofs.QuicPut16Contract
import Proofs.QuicPut16RISCV64Equal
import Proofs.QuicPut16RISCV64Trace

noncomputable section
namespace Quic.Put16.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Contract

private theorem projection : All Projected := by
  intro load c stack entry
  have observed := reached_observations_match c
  exact ⟨congrArg Prod.fst observed, congrArg Prod.snd observed⟩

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
    exact footprint_from_extents _ _ entry.textExtent entry.inputExtent entry.outputExtent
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

end Quic.Put16.RISCV64
