import Expected.QuicRingTidyScope
import Proofs.QuicRingTidyReference

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline

theorem assemble (s : Scope) (returns : s.statusAndReturn) (outputs : s.output)
    (bounds : s.bounds) (observations : s.observations) (disclosure : s.disclosure)
    (timing : s.timing) (internal : s.noExternalEffects) : Equal (requirements s) where
  referenceStatus := returns
  sufficientCapacity := returns
  referenceOutput := ⟨outputs, scan_matches_reference⟩
  priorContentsIndependent := disclosure
  rollback := ⟨returns, internal⟩
  commitPropagation := ⟨returns, internal⟩
  memoryBounds := ⟨bounds, byte_effects⟩
  resourceOwnership := ⟨bounds, internal⟩
  lifetime := ⟨returns, internal⟩
  noBorrowedPendingAccess := internal
  cancellationSafety := internal
  noDoubleRelease := internal
  transferredObligations := internal
  calleePreconditions := internal
  callingConvention := returns
  concurrency := ⟨bounds, internal⟩
  memoryOrdering := internal
  terminationAndBounds := returns
  progressAssumptions := ⟨returns, internal⟩
  confidentialityClassification := ⟨disclosure, observations⟩
  publicControlAndAddresses := observations
  callerConfidentialityObligations := observations
  timingModel := timing
  permittedDisclosure := ⟨disclosure, observations⟩
  otherTimingClaims := timing
  interactionReference := internal
  effectPaths := ⟨returns, internal⟩
  queuedOwnership := internal
  integrationClaims := internal

private theorem scan_public (a b : Nat → Bool) (capacity head count : Nat)
    (inside : head < capacity) (same : ∀ i, i < capacity → a i = b i) :
    scan a capacity head count = scan b capacity head count := by
  induction count generalizing head with
  | zero => rfl
  | succ n ih =>
    have nextInside : advanceHead capacity head < capacity := by
      unfold advanceHead
      split <;> omega
    simp only [scan, same head inside, ih _ nextInside]

theorem portable_disclosure : PortableDisclosure := by
  intro left right metadata records metadataExtent recordsExtent layout eq a start finish
  obtain ⟨capacity, head, count, live⟩ := eq
  have rightLayout : Layout metadata records metadataExtent recordsExtent
      (loadWord right metadata) (loadWord right (metadata + 8)) (loadWord right (metadata + 16)) := by
    rwa [← capacity, ← head, ← count]
  have leftEq := (byte_effects left metadata records metadataExtent recordsExtent layout).1
  have rightEq := (byte_effects right metadata records metadataExtent recordsExtent rightLayout).1
  rw [leftEq, rightEq]
  rw [← capacity, ← head, ← count, ← scan_public _ _ _ _ _ layout.headBound live]
  by_cases low : a < metadata + 16
  · have atHead : metadata + 8 ≤ a ∧ a < metadata + 8 + 8 := by omega
    have outsideCount : ¬ (metadata + 16 ≤ a ∧ a < metadata + 16 + 8) := by omega
    simp only [storeWord, dif_pos atHead, dif_neg outsideCount]
  · have atCount : metadata + 16 ≤ a ∧ a < metadata + 16 + 8 := by omega
    simp only [storeWord, dif_pos atCount]

end Quic.RingTidy.Registered
