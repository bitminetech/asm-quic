import Expected.QuicPTOPeriodUncappedBaseline

namespace Quic.PTOPeriodUncapped.Registered

theorem result_cases (w : PublicWords) :
    (result w).1 = 0 ∧ (result w).2.isSome ∨
    (result w).1 = 2 ∧ (result w).2 = none := by
  unfold result period
  dsimp only

  split <;> simp

theorem result_none (w : PublicWords) (h : (result w).1 ≠ 0) : (result w).2 = none :=
  (result_cases w).elim (fun ok => False.elim (h ok.1)) And.right

private theorem within (policy : AccessPolicy args stack) (e : Event)
    (allowed : Allowed args stack e) : Within policy e := by
  rcases allowed with ⟨read, write⟩ | ⟨sp, slot, event⟩
  · constructor
    · intro a seen i hi
      obtain ⟨width, loc⟩ := read a seen
      rw [width] at hi
      rcases loc with loc | loc | loc | loc | loc
      · simpa only [loc] using policy.spaceReadable i hi
      · simpa only [loc] using policy.connectionReadable smoothOffset (by simp) i hi
      · simpa only [loc] using policy.connectionReadable varianceOffset (by simp) i hi
      · simpa only [loc] using policy.connectionReadable delayOffset (by simp) i hi
      · simpa only [loc] using policy.connectionReadable countOffset (by simp) i hi
    · intro a seen i hi
      rw [write a seen] at hi ⊢
      exact policy.ownsOutput i hi
  · constructor
    · intro a seen i hi
      have pair : (sp, 8) = a := Option.some.inj ((congrArg Prod.fst event).symm.trans seen)
      subst a
      exact policy.returnReadable sp slot i hi
    · intro a seen
      rw [show e.2.2 = none from congrArg Prod.snd event] at seen
      contradiction

theorem baseline {p} (m : Target p) (status : referenceStatus m)
    (rollback : aborts m) (publicTrace : publicTrace m)
    (access : ∀ s e, e ∈ m.trace s → Allowed (m.publicView s).args
      (m.publicView s).returnAddressSlot e)
    (returned : Executes m fun load _ t => m.pc t = load.returnPC)
    (run : ∀ load s, m.entry load s → ∃ t,
      m.fetched s (m.trace s) t ∧ m.memory t = m.referenceMemory s ∧
      m.returned s t ∧ (m.trace s).length ≤ steps p) :
    Quic.Baseline.Equal (requirements p m) := by
  have effects : noEffects m := fun _ => rfl
  have publicCost : publicCost m := by
    intro s t same retire charge
    rw [publicTrace s t same]
  refine {
    referenceStatus := status
    sufficientCapacity := ?_
    referenceOutput := ?_
    priorContentsIndependent := publicTrace
    rollback := rollback
    commitPropagation := ⟨rollback, effects⟩
    memoryBounds := fun s e member => ⟨access s e member, fun policy => within policy e (access s e member)⟩
    resourceOwnership := effects
    lifetime := effects
    noBorrowedPendingAccess := effects
    cancellationSafety := effects
    noDoubleRelease := effects
    transferredObligations := effects
    calleePreconditions := effects
    callingConvention := ⟨fun load => ?_, returned⟩
    concurrency := ?_
    memoryOrdering := effects
    terminationAndBounds := ?_
    progressAssumptions := effects
    confidentialityClassification := publicTrace
    publicControlAndAddresses := publicTrace
    callerConfidentialityObligations := publicTrace
    timingModel := publicCost
    permittedDisclosure := ⟨status, publicTrace⟩
    otherTimingClaims := publicCost
    interactionReference := effects
    effectPaths := ⟨rollback, effects⟩
    queuedOwnership := effects
    integrationClaims := effects }
  · intro load s t entered fetched memory returned
    change ((result (m.publicView s).values).2.isSome → m.status t = 0) ∧
      (m.status t = 0 ∨ m.status t = 2)
    rw [status load s t entered fetched memory returned]
    rcases result_cases (m.publicView s).values with ⟨status, _⟩ | ⟨status, none⟩
    · simp [status]
    · simp [status, none]
  · intro load s entered
    obtain ⟨t, fetched, memory, returned, _⟩ := run load s entered
    exact ⟨t, fetched, memory, returned⟩
  · unfold Load.target Load.callPC
    bv_omega
  · intro s e member a write
    rcases access s e member with allowed | ⟨sp, _, observed⟩
    · exact allowed.2 a write
    · rw [show e.2.2 = none from congrArg Prod.snd observed] at write
      contradiction
  · intro load s entered
    obtain ⟨t, fetched, _, returned, bound⟩ := run load s entered
    exact ⟨t, fetched, returned, bound⟩

end Quic.PTOPeriodUncapped.Registered
