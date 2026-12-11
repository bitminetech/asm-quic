import Expected.QuicCCAckedX86_64Baseline
import Proofs.QuicCCAckedX86_64
import Proofs.QuicPut24Contract

namespace Quic.CCAcked.X86_64

open Quic.Put24.Contract Registered

private theorem publicTrace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ agrees
  rcases agrees with ⟨base, ccEq, sentPtrEq, sizePtrEq, stack, stateEq, sentEq, sizeEq⟩
  unfold expectedTrace
  rw [base, ccEq, sentPtrEq, sizePtrEq, stack, stateEq, sentEq, sizeEq]

private theorem publicDuration : PublicDuration := by
  intro b₁ b₂ s₁ s₂ agrees retireCost eventCost
  rw [publicTrace b₁ b₂ s₁ s₂ agrees]

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  have core : Baseline.Equal equalRequirements := quic_cc_acked.equal
  refine { core with
    sufficientCapacity := ?_
    rollback := ?_
    commitPropagation := ?_
    publicControlAndAddresses := publicTrace
    timingModel := publicDuration
    otherTimingClaims := publicDuration
    callingConvention := ⟨direct_target_after_slide os.profile, ?_, ?_⟩ }
  · intro load s t entered fetched returned memory
    exact returned.2.2.1
  · intro load s t entered fetched returned memory noWrite
    simpa [referenceMemory, noWrite] using memory
  · intro load s t entered fetched returned memory
    exact returned.2.2.1
  · intro load s entered
    obtain ⟨t, fetched, memory, returned, bound⟩ := core.callingConvention load.actualEntry s entered.core
    exact ⟨t, fetched, memory, returned, returned.1.trans entered.returnAddress, bound⟩
  · intro load s t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.CCAcked.X86_64
