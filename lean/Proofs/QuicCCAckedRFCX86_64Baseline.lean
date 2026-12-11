import Expected.QuicCCAckedRFCX86_64Baseline
import Proofs.QuicCCAckedRFCX86_64
import Proofs.QuicPut24Contract

namespace Quic.CCAckedRFC.X86_64

open Quic.Put24.Contract Registered

private theorem publicTrace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ agrees
  rcases agrees with ⟨base, ccEq, sentPtrEq, sizePtrEq, stack, stateEq, sentEq, sizeEq, flagPtrEq, flagEq⟩
  change CCAcked.X86_64.cc s₁ = CCAcked.X86_64.cc s₂ at ccEq
  change CCAcked.X86_64.sentPtr s₁ = CCAcked.X86_64.sentPtr s₂ at sentPtrEq
  change CCAcked.X86_64.sizePtr s₁ = CCAcked.X86_64.sizePtr s₂ at sizePtrEq
  change CCAcked.X86_64.before s₁ = CCAcked.X86_64.before s₂ at stateEq
  change CCAcked.X86_64.sent s₁ = CCAcked.X86_64.sent s₂ at sentEq
  change CCAcked.X86_64.ackedSize s₁ = CCAcked.X86_64.ackedSize s₂ at sizeEq
  unfold expectedTrace CCAcked.X86_64.expectedTrace
  rw [base, ccEq, sentPtrEq, sizePtrEq, stack, stateEq, sentEq, sizeEq, flagPtrEq, flagEq]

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
    rcases noWrite with flag | noWrite
    · have suppressed : underused s ≠ 0#64 := flag
      simpa only [referenceMemory, if_neg suppressed] using memory
    · by_cases flag : underused s = 0#64
      · simpa only [referenceMemory, if_pos flag, CCAcked.X86_64.referenceMemory, noWrite, Bool.false_eq_true, if_false] using memory
      · simpa only [referenceMemory, if_neg flag] using memory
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

end Quic.CCAckedRFC.X86_64
