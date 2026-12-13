import Expected.QuicRecvPNRISCV64
import Proofs.QuicRecvPNRISCV64Bounds
import Proofs.QuicRecvPNRISCV64Calls
import Proofs.QuicRecvPNRISCV64Independent

namespace Quic.RecvPN.RISCV64

open Quic.Baseline

theorem linux_equal : LinuxExpected := by
  have data := executionRefines
  have rollback := executionRollback
  have internal := executionFetch
  have safe := executionSafety
  have term := executionTerm
  have trace := executionConfidential
  have timing := executionTiming
  exact {
    referenceStatus := fun _ _ _ _ _ loaded run => referenceStatus loaded run
    sufficientCapacity := fun _ _ _ _ _ loaded run => (executionStatus loaded run).trans (by rw [initialCount loaded]; rfl)
    referenceOutput := data
    priorContentsIndependent := executionIndependent
    rollback := rollback
    commitPropagation := ⟨data, rollback⟩
    memoryBounds := safe
    resourceOwnership := ⟨safe, internal⟩
    lifetime := ⟨term, internal⟩
    noBorrowedPendingAccess := internal
    cancellationSafety := internal
    noDoubleRelease := internal
    transferredObligations := internal
    calleePreconditions := executionCallReady
    callingConvention := fun _ _ _ _ _ loaded run => (modelRun loaded run).2.2.2.2.2.abi
    concurrency := ⟨safe, internal⟩
    memoryOrdering := ⟨safe, internal⟩
    terminationAndBounds := term
    progressAssumptions := ⟨term, internal⟩
    confidentialityClassification := ⟨data, trace⟩
    publicControlAndAddresses := trace
    callerConfidentialityObligations := trace
    timingModel := timing
    permittedDisclosure := ⟨data, trace⟩
    otherTimingClaims := timing
    interactionReference := internal
    effectPaths := ⟨data, rollback, internal⟩
    queuedOwnership := internal
    integrationClaims := internal }

end Quic.RecvPN.RISCV64
