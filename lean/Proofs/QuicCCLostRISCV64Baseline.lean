import Expected.QuicCCLostRISCV64Baseline
import Proofs.QuicCCLostRISCV64
import Proofs.QuicPut24Contract

namespace Quic.CCLost.RISCV64

open Quic.Put24.Contract Registered

private theorem publicTrace : PublicTrace := by
  intro a b agrees
  rcases agrees with ⟨base, connEq, sentEq, nowEq, epoch, floor⟩
  unfold expectedTrace
  rw [base, connEq, sentEq, nowEq]
  by_cases advance : newEpoch (before a) (sentWord a)
  · have advance' := epoch.mp advance
    have floorEq := floor advance
    by_cases low : (before a).window.toNat / 2 < minimumWindow
    · simp [advance, advance', low, floorEq.mp low]
    · have low' : ¬ _ := fun h => low (floorEq.mpr h)
      simp [advance, advance', low, low']
  · have advance' : ¬ _ := fun h => advance (epoch.mpr h)
    simp [advance, advance']

private theorem publicDuration : PublicDuration := by
  intro a b agrees retireCost eventCost
  rw [publicTrace a b agrees]

private theorem baseline : Baseline.Equal linkedRequirements := by
  have core : Baseline.Equal equalRequirements := quic_cc_lost.equal
  refine { core with
    sufficientCapacity := ?_
    rollback := ?_
    commitPropagation := ?_
    publicControlAndAddresses := publicTrace
    timingModel := publicDuration
    otherTimingClaims := publicDuration
    callingConvention := ⟨direct_target_after_slide .linuxRV, core.callingConvention, ?_⟩ }
  · intro load c t entered fetched returned memory
    exact returned.2.1
  · intro load c t entered fetched returned memory noAdvance
    simpa [referenceMemory, noAdvance] using memory
  · intro load c t entered fetched returned memory
    exact returned.2.1
  · intro load c t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline

end Quic.CCLost.RISCV64
