import Expected.QuicRecvPNARM64
import Proofs.QuicRecvPNARM64WriteFootprint

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem rangeImagesAgree (m m' : ByteMemory) (space a : Nat) (old new : List Range)
    (enc : Encodes m space old) (enc' : Encodes m' space old)
    (field : countAt space a ∨ slotsAt space (max old.length new.length) a) :
    rangeImage m space new a = rangeImage m' space new a := by
  unfold rangeImage
  split
  · rfl
  · rename_i notCount
    split
    · rfl
    · rename_i noNew
      have prev : slotsAt space old.length a := by
        rcases field with count | slots
        · exact False.elim (notCount count)
        unfold slotsAt at slots noNew ⊢
        have outsideNew := fun h => noNew ⟨slots.1, h⟩
        unfold slotAddress rangesOffset at *
        omega
      have x := congrFun enc a
      have y := congrFun enc' a
      rw [rangeImage, if_neg notCount, dif_pos prev] at x y
      exact x.symm.trans y

private theorem countContains {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {a : Address} (inside : (countRegion s.layout).Contains a) :
    countAt s.layout.space.base.toNat a.toNat := by
  have valid := spaceValid loaded.geom
  have p := addrNat valid (show countOffset < spaceSize by decide)
  change (addr s.layout.space.base 72).toNat = s.layout.space.base.toNat + 72 at p
  change (addr s.layout.space.base 72).toNat ≤ a.toNat ∧
    a.toNat < (addr s.layout.space.base 72).toNat + 8 at inside
  rw [p] at inside
  exact inside

private theorem rangesContain {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {a : Address} {n : Nat} (inside : (rangeRegion s.layout n).Contains a) :
    slotsAt s.layout.space.base.toNat n a.toNat := by
  have valid := spaceValid loaded.geom
  have p := addrNat valid (show rangesOffset < spaceSize by decide)
  change (addr s.layout.space.base 80).toNat = s.layout.space.base.toNat + 80 at p
  change (addr s.layout.space.base 80).toNat ≤ a.toNat ∧
    a.toNat < (addr s.layout.space.base 80).toNat + 16*n at inside
  rw [p] at inside
  exact inside

theorem executionIndependent (os : OS) : Independent (model os) := by
  intro l l' s s' es es' cs cs' t t' loaded loaded' run run' same
  have count : (view (model os) s).count = (view (model os) s').count :=
    congrArg (fun p : Public => p.ack.count) same
  refine ⟨by rw [executionStatus loaded run, executionStatus loaded' run', count], ?_⟩
  intro a touched outside
  have stack : s.machine.sp = s'.machine.sp := congrArg Public.stack same
  have space : s.layout.space.base = s'.layout.space.base := congrArg Public.space same
  have seen : s.layout.seen.base = s'.layout.seen.base := congrArg Public.seen same
  have outside' : ¬ (localStack os.profile s'.machine.sp).Contains a := stack ▸ outside
  have ref := executionRefines os l s es cs t loaded run a outside
  have ref' := executionRefines os l' s' es' cs' t' loaded' run' a outside'
  change t.machine.mem.read8 a = t'.machine.mem.read8 a
  change t.machine.mem.read8 a =
    (memoryAfter (entryBytes s) s.layout.space.base.toNat s.layout.seen.base.toNat (outcome (model os) s) a.toNat).toBitVec at ref
  change t'.machine.mem.read8 a =
    (memoryAfter (entryBytes s') s'.layout.space.base.toNat s'.layout.seen.base.toNat (outcome (model os) s') a.toNat).toBitVec at ref'
  rw [ref, ref']
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨legal', plan, _⟩ := publicWalk same legal
    obtain ⟨_, packet, ranges⟩ := publicACKWords same legal
    have newRanges : selectedRanges s = selectedRanges s' := by
      simp only [selectedRanges, plan, packet, ranges]
    by_cases dup : (recvPlan s).2 = .duplicate
    · have dup' : (recvPlan s').2 = .duplicate := by rw [← plan]; exact dup
      have wrote := writtenInside (duplicateWrites loaded run legal dup) touched outside
      have field : s.layout.seenRegion.Contains a := by simpa using wrote
      change s.layout.seen.base.toNat ≤ a.toNat ∧ a.toNat < s.layout.seen.base.toNat + 8 at field
      rw [duplicateOutcome loaded legal dup, duplicateOutcome loaded' legal' dup', ← seen]
      simp [memoryAfter, field]
    · have fresh' : (recvPlan s').2 ≠ .duplicate := by rw [← plan]; exact dup
      rw [freshOutcome loaded legal dup, freshOutcome loaded' legal' fresh',
        rangeImageSpec, rangeImageSpec, ← space, ← seen, ← newRanges]
      split
      · rfl
      · rename_i noSeen
        have wrote := writtenInside (legalWrites loaded run legal) touched outside
        have field : countAt s.layout.space.base.toNat a.toNat ∨
            slotsAt s.layout.space.base.toNat (max (machineRanges s).length (selectedRanges s).length) a.toNat := by
          rcases wrote with ⟨_, output⟩ | ⟨_, count⟩ | ⟨_, ranges⟩
          · exact False.elim (noSeen output)
          · exact Or.inl (countContains loaded count)
          · exact Or.inr (by rw [rangeLength]; exact rangesContain loaded ranges)
        have enc := machineEncoding s'
        rw [← space, ← ranges] at enc
        rw [rangeImagesAgree _ _ _ _ _ _ (machineEncoding s) enc field]
  · have wrote := writtenInside (invalidWrites loaded run (Nat.lt_of_not_ge legal)) touched outside
    simp at wrote

private theorem equal (os : OS) : Equal (requirements (model os)) := by
  have data := executionRefines os
  have rollback : Across (model os) (fun _ s _ _ t => Rollback (model os) s t) := by
    intro l s es cs t loaded run
    exact executionRollback loaded run
  have internal : Across (model os) (fun l _ es _ _ => ∀ e ∈ es,
      ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc) := by
    intro l s es cs t loaded run
    exact executionFetchBounds loaded.geom run.2.2
  have safe := executionSafe os
  have term := terminationAndBounds os
  have trace := executionConfidentialTrace os
  have timing := executionPublicTiming os
  exact {
    referenceStatus := fun _ _ _ _ _ loaded run => referenceStatus loaded run
    sufficientCapacity := fun _ _ _ _ _ loaded run => executionStatus loaded run
    referenceOutput := data
    priorContentsIndependent := executionIndependent os
    rollback := rollback
    commitPropagation := ⟨data, rollback⟩
    memoryBounds := safe
    resourceOwnership := ⟨safe, internal⟩
    lifetime := ⟨term, internal⟩
    noBorrowedPendingAccess := internal
    cancellationSafety := internal
    noDoubleRelease := internal
    transferredObligations := internal
    calleePreconditions := fun _ _ _ _ _ loaded run => executionCalleePreconditions loaded run
    callingConvention := executionABI os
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

theorem linux_equal : LinuxExpected := equal .linux
theorem macos_equal : MacosExpected := equal .macos
theorem windows_equal : WindowsExpected := equal .windows

end Quic.RecvPN.ARM64
