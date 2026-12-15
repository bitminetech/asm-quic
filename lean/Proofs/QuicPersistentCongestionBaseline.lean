import Proofs.QuicPersistentCongestionLinked
import Proofs.QuicPersistentCongestionObservations
import Proofs.QuicPersistentCongestionArithmetic

namespace Quic.PersistentCongestion.Baseline

open Quic.Put24.Contract (Profile)

private def writesTaken (c : PublicControls) : Bool :=
  c.fitVariance && c.firstAddFits && c.secondAddFits && c.doubleFits && c.tripleFits && c.aboveDuration

private theorem compare_writes (s : RecoveryState) (span : Word) :
    writesTaken (controls s span) = decide (s.duration < span.toNat) := by
  rw [← arithmetic span s]
  simp only [writesTaken, controls, exceedsChecked, unsignedOverflow, carry]
  repeat' (split <;> simp_all [Bool.and_assoc])

private theorem observed_writes (isa : ISA) (a : Addresses) (c : PublicControls) :
    ((trace isa a c).filterMap fun event => event.2.2).map Prod.fst =
    if writesTaken c then [a.conn+0x8b8, a.conn+0x8c8, a.conn+0x8d8] else [] := by
  rcases c with ⟨variance,floor,sum,delay,double,triple,span⟩
  cases isa <;> cases variance <;> cases floor <;> cases sum <;> cases delay <;>
    cases double <;> cases triple <;> cases span <;> rfl

private theorem exact_writes : ExpectedWrites := by
  intro isa a s span
  rw [observed_writes, compare_writes]
  by_cases reacts : s.duration < span.toNat
  · simp [plannedWrites, reacts]
  · simp [plannedWrites, reacts]

theorem registered (r : CoreClaims) (result : r.result) (capacity : r.capacity)
    (rollback : r.rollback) (frame : r.frame) (execution : r.execution)
    (determinism : r.deterministic) (effects : r.effects) (integration : r.integration) :
    Quic.Baseline.Equal (requirements r) where
  referenceStatus := result
  sufficientCapacity := ⟨capacity,execution⟩
  referenceOutput := ⟨result,frame⟩
  priorContentsIndependent := independent_writes
  rollback := rollback
  commitPropagation := ⟨result,exact_writes⟩
  memoryBounds := footprint
  resourceOwnership := ⟨capacity,leases⟩
  lifetime := ⟨execution,effects⟩
  noBorrowedPendingAccess := effects
  cancellationSafety := effects
  noDoubleRelease := effects
  transferredObligations := effects
  calleePreconditions := ⟨capacity,integration⟩
  callingConvention := ⟨result,integration⟩
  concurrency := concurrency
  memoryOrdering := ⟨effects,concurrency⟩
  terminationAndBounds := ⟨execution,determinism⟩
  progressAssumptions := ⟨capacity,execution⟩
  confidentialityClassification := public_trace
  publicControlAndAddresses := public_trace
  callerConfidentialityObligations := public_trace
  timingModel := public_timing
  permittedDisclosure := public_trace
  otherTimingClaims := public_timing
  interactionReference := effects
  effectPaths := ⟨effects,exact_writes⟩
  queuedOwnership := effects
  integrationClaims := integration

end Quic.PersistentCongestion.Baseline
