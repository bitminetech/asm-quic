import Expected.QuicConnCloseBaseline

namespace Quic.ConnClose.Registered

theorem baseline {p} (m : Target p)
    (replay : Replay m)
    (referenceZero : ∀ s, m.referenceStatus s = 0)
    (status : statusOutOfRange m)
    (deterministic : sameTrace m)
    (bounded : ∀ s trace, m.schedule s trace → ∀ e ∈ trace, BoundedAccess p (m.publicView s) e)
    (returns : Executes m fun l _ _ t => m.pc t = l.returnPC)
    (effect : effects m)
    (run : ∀ l s, m.entry l s → ∃ trace t, Run m l s t trace ∧ m.calls l s trace t ∧ trace.length ≤ steps p) :
    Quic.Baseline.Equal (requirements p m) := by
  have refStatus : statusCorrect m := by
    intro l s trace t ent run
    exact (status l s trace t ent run).trans (referenceZero s).symm
  have rolled : rollback m := by
    intro l s trace t entered ran failed
    exact False.elim (failed (status l s trace t entered ran))
  have calls : callBound m := by
    intro l s entered
    obtain ⟨trace, t, ran, leaf, _⟩ := run l s entered
    exact ⟨trace, t, ran, leaf⟩
  have costEqual : sameCost m := by
    intro s t a b same sa sb ret charge
    rw [deterministic s t a b same sa sb]
  exact {
    referenceStatus := refStatus
    sufficientCapacity := status
    referenceOutput := ⟨replay, fun l s entered => by
      obtain ⟨trace, t, ran, _, _⟩ := run l s entered
      exact ⟨trace, t, ran⟩⟩
    priorContentsIndependent := deterministic
    rollback := rolled
    commitPropagation := ⟨refStatus, effect⟩
    memoryBounds := fun s trace schedule e member => by
      obtain ⟨reads, writes⟩ := bounded s trace schedule e member
      exact ⟨⟨reads, writes⟩, fun policy =>
        ⟨fun r seen => policy.read r (reads r seen), fun w seen => policy.write w (writes w seen)⟩⟩
    resourceOwnership := effect
    lifetime := effect
    noBorrowedPendingAccess := effect
    cancellationSafety := ⟨refStatus, effect⟩
    noDoubleRelease := effect
    transferredObligations := effect
    calleePreconditions := calls
    callingConvention := fun l s trace t entered ran => ⟨ran.2.2.2, returns l s trace t entered ran⟩
    concurrency := fun s trace schedule e member => (bounded s trace schedule e member).2
    memoryOrdering := effect
    terminationAndBounds := fun l s entered => by
      obtain ⟨trace, t, ran, _, bound⟩ := run l s entered
      exact ⟨trace, t, ran, bound⟩
    progressAssumptions := effect
    confidentialityClassification := deterministic
    publicControlAndAddresses := deterministic
    callerConfidentialityObligations := deterministic
    timingModel := costEqual
    permittedDisclosure := ⟨refStatus, deterministic⟩
    otherTimingClaims := costEqual
    interactionReference := effect
    effectPaths := ⟨rolled, effect⟩
    queuedOwnership := effect
    integrationClaims := calls }

end Quic.ConnClose.Registered
