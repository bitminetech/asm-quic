import Init

namespace Quic.Baseline

abbrev Address := BitVec 64

/-- An independently established accessible extent; it must not wrap. -/
structure Region where
  base : Address
  size : Nat

def Region.Valid (r : Region) : Prop := r.base.toNat + r.size ≤ 2 ^ 64
def Region.Contains (r : Region) (a : Address) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size
def Region.Disjoint (a b : Region) : Prop :=
  ∀ p, a.Contains p → ¬ b.Contains p

/-- The independently fixed, target-specific propositions for an equal claim.
The target instantiation must define every field over all permitted entries and
executions. Inapplicable properties require a target-specific justification. -/
structure Requirements where
  image : List UInt8
  referenceStatus : Prop
  sufficientCapacity : Prop
  referenceOutput : Prop
  priorContentsIndependent : Prop
  rollback : Prop
  commitPropagation : Prop
  memoryBounds : Prop
  resourceOwnership : Prop
  lifetime : Prop
  noBorrowedPendingAccess : Prop
  cancellationSafety : Prop
  noDoubleRelease : Prop
  transferredObligations : Prop
  calleePreconditions : Prop
  callingConvention : Prop
  concurrency : Prop
  memoryOrdering : Prop
  terminationAndBounds : Prop
  progressAssumptions : Prop
  confidentialityClassification : Prop
  publicControlAndAddresses : Prop
  callerConfidentialityObligations : Prop
  timingModel : Prop
  permittedDisclosure : Prop
  otherTimingClaims : Prop
  interactionReference : Prop
  effectPaths : Prop
  queuedOwnership : Prop
  integrationClaims : Prop

/-- A baseline proof supplies every required target proposition. -/
structure Equal (r : Requirements) : Prop where
  referenceStatus : r.referenceStatus
  sufficientCapacity : r.sufficientCapacity
  referenceOutput : r.referenceOutput
  priorContentsIndependent : r.priorContentsIndependent
  rollback : r.rollback
  commitPropagation : r.commitPropagation
  memoryBounds : r.memoryBounds
  resourceOwnership : r.resourceOwnership
  lifetime : r.lifetime
  noBorrowedPendingAccess : r.noBorrowedPendingAccess
  cancellationSafety : r.cancellationSafety
  noDoubleRelease : r.noDoubleRelease
  transferredObligations : r.transferredObligations
  calleePreconditions : r.calleePreconditions
  callingConvention : r.callingConvention
  concurrency : r.concurrency
  memoryOrdering : r.memoryOrdering
  terminationAndBounds : r.terminationAndBounds
  progressAssumptions : r.progressAssumptions
  confidentialityClassification : r.confidentialityClassification
  publicControlAndAddresses : r.publicControlAndAddresses
  callerConfidentialityObligations : r.callerConfidentialityObligations
  timingModel : r.timingModel
  permittedDisclosure : r.permittedDisclosure
  otherTimingClaims : r.otherTimingClaims
  interactionReference : r.interactionReference
  effectPaths : r.effectPaths
  queuedOwnership : r.queuedOwnership
  integrationClaims : r.integrationClaims

end Quic.Baseline
