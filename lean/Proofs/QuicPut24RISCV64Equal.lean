import Requirements.QuicPut24RISCV64Equal
import Proofs.QuicPut24RISCV64Entry

noncomputable section
namespace Quic.Put24.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.RISCV64 Quic.RISCV64.LinuxRAM

theorem execution : Execution := by
  intro c
  exact whole_call c.entry

theorem reference_guarantee : ReferenceGuarantee := by
  intro c
  have result := after_return_reference c.state c.pc c.physical0 c.physical1 c.physical2 c.target
    (UInt64.ofBitVec (value c)) c.entry.physicalDistinct01 c.entry.physicalDistinct02 c.entry.physicalDistinct12
  simpa [outputBytes, final] using result

theorem prior_independent : PriorIndependent := by
  intro a b same
  rw [reference_guarantee a, reference_guarantee b, same]

theorem frame_guarantee : FrameGuarantee := by
  intro c index h0 h1 h2
  exact after_return_frame c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target index h0 h1 h2

theorem call_guarantee : CallGuarantee := by
  intro c
  exact ⟨after_return_status c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target,
    after_return_pc c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target,
    after_return_register_frame c.state c.pc (value c) c.physical0 c.physical1 c.physical2 c.target⟩

theorem public_trace : PublicTrace := by
  intro a b eq
  rcases eq with ⟨hpc, hi, ho⟩
  simp [observations, hpc, hi, ho]

theorem coverage : Coverage := by unfold Coverage; decide +kernel

theorem equal : EqualExpected := by
  exact {
    referenceStatus := call_guarantee
    sufficientCapacity := frame_guarantee
    referenceOutput := reference_guarantee
    priorContentsIndependent := prior_independent
    rollback := call_guarantee
    commitPropagation := reference_guarantee
    memoryBounds := frame_guarantee
    resourceOwnership := frame_guarantee
    lifetime := frame_guarantee
    noBorrowedPendingAccess := frame_guarantee
    cancellationSafety := frame_guarantee
    noDoubleRelease := frame_guarantee
    transferredObligations := frame_guarantee
    calleePreconditions := call_guarantee
    callingConvention := call_guarantee
    concurrency := frame_guarantee
    memoryOrdering := execution
    terminationAndBounds := execution
    progressAssumptions := execution
    confidentialityClassification := public_trace
    publicControlAndAddresses := public_trace
    callerConfidentialityObligations := public_trace
    timingModel := coverage
    permittedDisclosure := reference_guarantee
    otherTimingClaims := coverage
    interactionReference := frame_guarantee
    effectPaths := frame_guarantee
    queuedOwnership := frame_guarantee
    integrationClaims := call_guarantee
  }

end Quic.Put24.RISCV64Entry
