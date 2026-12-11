import Expected.QuicCCAckedRFCRISCV64Baseline
import Proofs.QuicCCAckedRFCRISCV64
import Proofs.QuicPut24Contract

namespace Quic.CCAckedRFC.RISCV64

open Quic.Put24.Contract Registered

private theorem publicTrace : PublicTrace := by
  intro a b agrees
  rcases agrees with ⟨base, body, ccEq, sentPtrEq, sizePtrEq, stateEq, sentEq, sizeEq, flagPtr, flag⟩
  unfold expectedTrace CCAcked.RISCV64.expectedTrace
  rw [base, body, ccEq, sentPtrEq, sizePtrEq, stateEq, sentEq, sizeEq, flagPtr, flag]

private theorem publicDuration : PublicDuration := by
  intro a b agrees retireCost eventCost
  rw [publicTrace a b agrees]

private theorem baseline : Baseline.Equal linkedRequirements := by
  have core : Baseline.Equal equalRequirements := quic_cc_acked.equal
  refine { core with
    sufficientCapacity := ?_
    rollback := ?_
    commitPropagation := ?_
    publicControlAndAddresses := publicTrace
    timingModel := publicDuration
    otherTimingClaims := publicDuration
    callingConvention := ⟨direct_target_after_slide .linuxRV, ?_, ?_⟩ }
  · intro load c t entered fetched returned memory
    exact returned.2.1
  · intro load c t entered fetched returned memory noWrite
    have original : c.body.p.entry.mem = c.entry.mem := by rw [c.bodyEntryEq]; rfl
    rcases noWrite with flag | noWrite
    · have suppressed : underused c ≠ 0#64 := flag
      simpa only [referenceMemory, if_neg suppressed] using memory
    · by_cases flag : underused c = 0#64 <;>
        simpa [referenceMemory, flag, CCAcked.RISCV64.referenceMemory, noWrite, original] using memory
  · intro load c t entered fetched returned memory
    exact returned.2.1
  · intro load c entered
    obtain ⟨t, fetched, memory, returned, bound⟩ := core.callingConvention c
    exact ⟨t, fetched, memory, returned, returned.1.trans (congrArg some entered.returnAddress), bound⟩
  · intro load c t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline

end Quic.CCAckedRFC.RISCV64
