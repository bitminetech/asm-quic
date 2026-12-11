import Expected.QuicRTTSampleRISCV64Baseline
import Proofs.QuicRTTSampleRISCV64
import Proofs.QuicPut24Contract

namespace Quic.RTTSample.RISCV64

open Quic.Put24.Contract Registered

private theorem publicTrace : PublicTrace := by
  intro a b agrees
  rcases agrees with ⟨base, connEq, latestPtrEq, delayPtrEq, nowPtrEq, stateEq, latestEq, delayEq, confirmedEq, capEq⟩
  unfold expectedTrace
  rw [base, connEq, latestPtrEq, delayPtrEq, nowPtrEq, stateEq, latestEq, delayEq, confirmedEq, capEq]

private theorem publicDuration : PublicDuration := by
  intro a b agrees retireCost eventCost
  rw [publicTrace a b agrees]

private theorem baseline : Baseline.Equal linkedRequirements := by
  have core : Baseline.Equal equalRequirements := Quic.RTTSample.RISCV64.equal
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
  · intro load c t entered fetched returned memory failure
    exact (failure returned.2.1).elim
  · intro load c t entered fetched returned memory
    exact returned.2.1
  · intro load c entered
    obtain ⟨t, fetched, memory, returned, bound⟩ := core.callingConvention c
    exact ⟨t, fetched, memory, returned, returned.1.trans (congrArg some entered.returnAddress), bound⟩
  · intro load c t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline

end Quic.RTTSample.RISCV64
