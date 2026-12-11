import Expected.QuicCCLostX86_64Baseline
import Proofs.QuicCCLostX86_64
import Proofs.QuicPut24Contract

namespace Quic.CCLost.X86_64

open Quic.Put24.Contract Registered

private theorem publicTrace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ agrees
  rcases agrees with ⟨base, connEq, sentEq, nowEq, stack, epoch, floor⟩
  unfold expectedTrace
  rw [base, connEq, sentEq, nowEq, stack]
  by_cases advance : newEpoch (before s₁) (sent s₁)
  · have advance' := epoch.mp advance
    have floorEq := floor advance
    by_cases low : (before s₁).window.toNat / 2 < minimumWindow
    · simp [advance, advance', low, floorEq.mp low]
    · have low' : ¬ _ := fun h => low (floorEq.mpr h)
      simp [advance, advance', low, low']
  · have advance' : ¬ _ := fun h => advance (epoch.mpr h)
    simp [advance, advance']

private theorem publicDuration : PublicDuration := by
  intro b₁ b₂ s₁ s₂ agrees retireCost eventCost
  rw [publicTrace b₁ b₂ s₁ s₂ agrees]

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  have core : Baseline.Equal equalRequirements := quic_cc_lost.equal
  refine { core with
    sufficientCapacity := ?_
    rollback := ?_
    commitPropagation := ?_
    publicControlAndAddresses := publicTrace
    timingModel := publicDuration
    otherTimingClaims := publicDuration
    callingConvention := ⟨direct_target_after_slide os.profile, core.callingConvention, ?_⟩ }
  · intro load s t entered fetched returned memory
    exact by rw [returned.2.1]
  · intro load s t entered fetched returned memory noAdvance
    simpa [referenceMemory, noAdvance] using memory
  · intro load s t entered fetched returned memory
    exact by rw [returned.2.1]
  · intro load s t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.CCLost.X86_64
