import Expected.QuicRingTidyContract
import Expected.QuicRingTidyLinked

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline Quic.Put24.Contract

/-- The status, memory, ABI, observed leases and trace obligations quantify over
the admitted states of the independently fixed interpreter models. -/
structure Scope where
  image : List UInt8
  statusAndReturn : Prop
  output : Prop
  bounds : Prop
  observations : Prop
  disclosure : Prop
  timing : Prop
  noExternalEffects : Prop

/-- The leaf only prepares in-memory results within the caller's exclusive
borrow. The enclosing operation owns that state and controls publication. -/
def requirements (s : Scope) : Requirements where
  image := s.image
  referenceStatus := s.statusAndReturn
  sufficientCapacity := s.statusAndReturn
  referenceOutput := s.output ∧ ScanExpected
  priorContentsIndependent := s.disclosure
  rollback := s.statusAndReturn ∧ s.noExternalEffects
  commitPropagation := s.statusAndReturn ∧ s.noExternalEffects
  memoryBounds := s.bounds ∧ ByteEffectsExpected
  resourceOwnership := s.bounds ∧ s.noExternalEffects
  lifetime := s.statusAndReturn ∧ s.noExternalEffects
  noBorrowedPendingAccess := s.noExternalEffects
  cancellationSafety := s.noExternalEffects
  noDoubleRelease := s.noExternalEffects
  transferredObligations := s.noExternalEffects
  calleePreconditions := s.noExternalEffects
  callingConvention := s.statusAndReturn
  concurrency := s.bounds ∧ s.noExternalEffects
  memoryOrdering := s.noExternalEffects
  terminationAndBounds := s.statusAndReturn
  progressAssumptions := s.statusAndReturn ∧ s.noExternalEffects
  confidentialityClassification := s.disclosure ∧ s.observations
  publicControlAndAddresses := s.observations
  callerConfidentialityObligations := s.observations
  timingModel := s.timing
  permittedDisclosure := s.disclosure ∧ s.observations
  otherTimingClaims := s.timing
  interactionReference := s.noExternalEffects
  effectPaths := s.statusAndReturn ∧ s.noExternalEffects
  queuedOwnership := s.noExternalEffects
  integrationClaims := s.noExternalEffects

def Duration {Event : Type} (retire : Nat) (cost : Event → Nat) (events : List Event) : Nat :=
  retire * events.length + (events.map cost).sum

def PublicMemory (left right : ByteMemory) (metadata records : Nat) : Prop :=
  loadWord left metadata = loadWord right metadata ∧
  loadWord left (metadata + 8) = loadWord right (metadata + 8) ∧
  loadWord left (metadata + 16) = loadWord right (metadata + 16) ∧
  ∀ i, i < loadWord left metadata → liveAt left records i = liveAt right records i

def PortableDisclosure : Prop :=
  ∀ (left right : ByteMemory) (metadata records metadataExtent recordsExtent : Nat),
    Layout metadata records metadataExtent recordsExtent
      (loadWord left metadata) (loadWord left (metadata + 8)) (loadWord left (metadata + 16)) →
    PublicMemory left right metadata records →
    ∀ a, metadata + 8 ≤ a → a < metadata + 24 →
      memoryAfter left metadata records a = memoryAfter right metadata records a

end Quic.RingTidy.Registered
