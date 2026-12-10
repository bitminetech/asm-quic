import Expected.QuicPut24Contract

namespace Quic.Put24.Contract

open Quic.Baseline

theorem offset_fits (base : Address) (size offset width : Nat)
    (extent : (Region.mk base size).Valid) (bounds : offset + width ≤ size)
    (positive : 0 < width) :
    Fits ⟨base, size⟩ ⟨kind, base + BitVec.ofNat 64 offset, width⟩ := by
  simp only [Region.Valid] at extent
  have off : offset < 2 ^ 64 := by omega
  have sum : base.toNat + offset < 2 ^ 64 := by omega
  have eq : (base + BitVec.ofNat 64 offset).toNat = base.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off, Nat.mod_eq_of_lt sum]
  simp only [Fits, eq]
  omega

theorem footprint_from_extents (p : Profile) (key : Public)
    (text : (Region.mk key.entry p.textSize).Valid)
    (input : (Region.mk key.input 8).Valid)
    (output : (Region.mk key.output 3).Valid)
    (stack : p.stack = 8 → (Region.mk key.stack 8).Valid) :
    Footprint p key := by
  constructor
  · intro e he
    cases p <;>
      simp only [fetches, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he <;>
      (rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | he
       all_goals first
       | exact offset_fits _ _ _ _ text (by decide) (by decide)
       | rcases he with rfl | rfl | rfl <;> exact offset_fits _ _ _ _ text (by decide) (by decide)
       | rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
           exact offset_fits _ _ _ _ text (by decide) (by decide))
  · intro e he
    cases p <;>
      simp only [dataAccesses, Profile.stack, if_true, if_false, Nat.reduceEqDiff,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he <;>
      (rcases he with rfl | rfl | rfl | he
       all_goals first
       | exact Or.inl (by simpa using (offset_fits key.input 8 0 4 (kind := .read) input (by decide) (by decide)))
       | exact Or.inl (by simpa using (offset_fits key.input 8 0 8 (kind := .read) input (by decide) (by decide)))
       | simpa using (offset_fits key.output 3 0 1 (kind := .write) output (by decide) (by decide))
       | simpa using (offset_fits key.output 3 1 1 (kind := .write) output (by decide) (by decide))
       | subst e; simpa using (offset_fits key.output 3 2 1 (kind := .write) output (by decide) (by decide))
       | rcases he with rfl | rfl
         · simpa using (offset_fits key.output 3 2 1 (kind := .write) output (by decide) (by decide))
         · exact Or.inr (by simpa [Profile.stack] using
             (offset_fits key.stack 8 0 8 (kind := .read) (stack rfl) (by decide) (by decide))))

/-- Each incoming direct call has the same relative target after
the loader applies its common slide. The static artifact check supplies
`linked` by decoding that artifact's branch displacement. -/
theorem direct_target_after_slide (p : Profile) : LoadPreserved p := by
  intro load
  rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
  bv_omega

/-- For regions in a common backing address space, disjoint caller leases
exclude any conflicting pair of bytes in two executions' footprints. -/
theorem disjoint_accesses (a b : Region) (first second : Event)
    (firstFits : Fits a first) (secondFits : Fits b second)
    (exclusive : AllowsConcurrent a b (first.kind == .write) (second.kind == .write))
    (write : (first.kind == .write) = true ∨ (second.kind == .write) = true) :
    ∀ address : Address,
      first.address.toNat ≤ address.toNat →
      address.toNat < first.address.toNat + first.width →
      second.address.toNat ≤ address.toNat →
      address.toNat < second.address.toNat + second.width → False := by
  intro address fLo fHi sLo sHi
  have hd := exclusive write address
  simp only [Fits] at firstFits secondFits
  simp only [Region.Contains] at hd
  exact hd ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

theorem equal_of_evidence (r : Evidence)
    (loading : r.loading) (status : r.status) (capacity : r.capacity) (output : r.output)
    (independence : r.independence) (rollback : r.rollback) (commits : r.commits)
    (footprint : r.footprint) (abi : r.abi) (execution : r.execution) (trace : r.trace)
    (disclosure : r.disclosure) (timing : r.timing) (interaction : r.interaction) :
    Equal (requirements r) :=
  { referenceStatus := status, sufficientCapacity := capacity, referenceOutput := output
    priorContentsIndependent := independence, rollback := rollback, commitPropagation := commits
    memoryBounds := footprint, resourceOwnership := ⟨footprint, interaction⟩
    lifetime := ⟨execution, interaction⟩, noBorrowedPendingAccess := interaction
    cancellationSafety := interaction, noDoubleRelease := interaction
    transferredObligations := interaction, calleePreconditions := interaction
    callingConvention := ⟨loading, abi⟩, concurrency := ⟨footprint, interaction⟩, memoryOrdering := interaction
    terminationAndBounds := execution, progressAssumptions := ⟨execution, interaction⟩
    confidentialityClassification := disclosure, publicControlAndAddresses := trace
    callerConfidentialityObligations := trace, timingModel := timing, permittedDisclosure := disclosure
    otherTimingClaims := timing, interactionReference := interaction
    effectPaths := ⟨rollback, interaction⟩, queuedOwnership := interaction
    integrationClaims := interaction }

end Quic.Put24.Contract
