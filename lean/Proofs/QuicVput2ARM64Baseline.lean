import Expected.QuicVput2ARM64Baseline
import Proofs.QuicVput2Contract
import Proofs.QuicVput2ARM64Equal

namespace Quic.Vput2.ARM64

open Arm64 Quic.Put24.Contract Contract

private theorem projection (os : OS) : All os (@Projected os) := by
  intro load s entry
  simp only [Projected, publicKey]
  rw [instruction_projection, observations_exact _ _ entry.machine, entry.link]

private theorem priorIndependent : PriorIndependent := by
  intro b₁ b₂ s₁ s₂ e₁ e₂ same
  let v := UInt64.ofBitVec (s₁.mem.read64 (s₁.readReg64 .x0))
  have bound : v.toNat < 16384 := e₁.valueBound
  rw [equal.referenceOutput b₁ s₁ v bound e₁ rfl,
    equal.referenceOutput b₂ s₂ v bound e₂ same.symm]

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  unfold requirementsFor
  apply equal_of_evidence
  · exact direct_target_after_slide _
  · exact equal.referenceStatus
  · intro load s entry
    rw [equal.referenceStatus _ _ entry.machine]
    decide
  · exact equal.referenceOutput
  · exact priorIndependent
  · intro load s entry failure
    exact (failure (equal.referenceStatus _ _ entry.machine)).elim
  · exact ⟨equal.commitPropagation, equal.referenceStatus⟩
  · refine ⟨equal.memoryBounds, ?_⟩
    intro load s entry
    apply Quic.Vput2.Contract.footprint_from_extents
    · cases os <;> exact entry.machine.imageExtent
    · exact entry.machine.inputExtent
    · exact entry.machine.outputExtent
    · intro impossible
      cases os <;> contradiction
  · refine ⟨equal.callingConvention, ?_⟩
    intro load s entry
    exact (equal.callingConvention _ _ entry.machine).2.1.trans entry.link
  · exact equal.terminationAndBounds
  · exact ⟨projection os, equal.publicControlAndAddresses⟩
  · exact ⟨equal.referenceOutput, equal.commitPropagation⟩
  · intro load s entry
    exact ⟨projection os load s entry, fun _ _ _ same => congrArg _ same⟩
  · exact ⟨equal.otherTimingClaims, equal.interactionReference⟩

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Vput2.ARM64
