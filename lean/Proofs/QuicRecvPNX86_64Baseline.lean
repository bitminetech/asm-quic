import Expected.QuicRecvPNX86_64
import Proofs.QuicRecvPNX86Safety
import Proofs.QuicRecvPNX86Calls

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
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
  have valid := spaceRegionValid loaded
  change s.layout.space.base.toNat + 496 ≤ 2^64 at valid
  have p := addrValue s.layout.space.base 72 (by omega)
  change (addr s.layout.space.base 72).toNat = s.layout.space.base.toNat + 72 at p
  change (addr s.layout.space.base 72).toNat ≤ a.toNat ∧
    a.toNat < (addr s.layout.space.base 72).toNat + 8 at inside
  rw [p] at inside
  exact inside

private theorem rangesContain {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {a : Address} {n : Nat} (inside : (rangeRegion s.layout n).Contains a) :
    slotsAt s.layout.space.base.toNat n a.toNat := by
  have valid := spaceRegionValid loaded
  change s.layout.space.base.toNat + 496 ≤ 2^64 at valid
  have p := addrValue s.layout.space.base 80 (by omega)
  change (addr s.layout.space.base 80).toNat = s.layout.space.base.toNat + 80 at p
  change (addr s.layout.space.base 80).toNat ≤ a.toNat ∧
    a.toNat < (addr s.layout.space.base 80).toNat + 16*n at inside
  rw [p] at inside
  exact inside

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private theorem writeLocated {os : OS} {g : Guest} {es : List Access} {a : Address}
    {publish mutate : Bool} {slots : Nat} (all : dataBounds (os := os) g publish mutate slots es)
    (touched : WrittenBy es a) (outside : ¬ (localStack os.profile g.machine.regs.rsp).Contains a) :
    (publish = true ∧ g.layout.seenRegion.Contains a) ∨
    (mutate = true ∧ ((countRegion g.layout).Contains a ∨ (rangeRegion g.layout slots).Contains a)) := by
  obtain ⟨event, member, x, n, write, inside⟩ := touched
  have fits := (all event member).2
  rw [write] at fits
  change _ ∨ _ ∨ _ at fits
  have subset (r : Region) (fit : Fits r x n) : r.Contains a :=
    ⟨Nat.le_trans fit.1 inside.1, Nat.lt_of_lt_of_le inside.2 fit.2⟩
  rcases fits with stack | ⟨publishes, seen⟩ | ⟨mutates, count | ranges⟩
  · exact False.elim (outside (subset _ stack))
  · exact Or.inl ⟨publishes, subset _ seen⟩
  · exact Or.inr ⟨mutates, Or.inl (subset _ count)⟩
  · exact Or.inr ⟨mutates, Or.inr (subset _ ranges)⟩

private theorem selectedSlots (g : Guest) :
    writeSlots g (bodyAction g) ≤ max (machineRanges g).length (selectedRanges g).length := by
  have bound := actionBound g
  unfold selectedRanges
  generalize actionEq : bodyAction g = u at bound ⊢
  cases u with
  | insert i =>
    rw [writeSlots, ← rangesLength g]
    change min ((machineRanges g).length+1) capacity ≤
      max (machineRanges g).length (insertRanges (machineRanges g) i (machinePacket g).toNat).length
    rw [insertRangesLength _ _ _ ((rangesLength g).symm ▸ bound)]
    exact Nat.le_max_right _ _
  | duplicate | raise | lower | bridge =>
    change (machineCount g).toNat ≤ max (machineRanges g).length _
    rw [← rangesLength g]
    exact Nat.le_max_left _ _

theorem executionIndependent (os : OS) : Independent (model os) := by
  intro l l' g g' es es' cs cs' t t' loaded loaded' run run' keyEq
  have same := comparison loaded loaded' keyEq
  have count : (view (model os) g).count = (view (model os) g').count :=
    congrArg (fun p : Public => p.ack.count) keyEq
  refine ⟨by rw [executionStatus loaded run, executionStatus loaded' run', count], ?_⟩
  intro a touched outside
  have outside' : ¬ (localStack os.profile g'.machine.regs.rsp).Contains a := same.stack ▸ outside
  have ref := executionRefines os l g es cs t loaded run a outside
  have ref' := executionRefines os l' g' es' cs' t' loaded' run' a outside'
  change t.machine.mem.read a = t'.machine.mem.read a
  change t.machine.mem.read a =
    (memoryAfter (entryBytes g) g.layout.space.base.toNat g.layout.seen.base.toNat (outcome (model os) g) a.toNat).toBitVec at ref
  change t'.machine.mem.read a =
    (memoryAfter (entryBytes g') g'.layout.space.base.toNat g'.layout.seen.base.toNat (outcome (model os) g') a.toNat).toBitVec at ref'
  rw [ref, ref']
  obtain ⟨_, _, _, actual, _, outcomeTrace, _, _⟩ := executeReceiver loaded
  have data := resultData loaded ((deterministic run.2.2 actual).1.symm ▸ outcomeTrace)
  by_cases legal : (machineCount g).toNat ≤ 12
  · rw [if_pos legal] at data
    have action := publicAction loaded loaded' same legal
    have newRanges : selectedRanges g = selectedRanges g' := by
      simp only [selectedRanges, action, same.pn, same.ranges legal]
    have wrote := writeLocated data touched outside
    rw [recordedOutcome loaded legal, recordedOutcome loaded' (same.count ▸ legal),
      ← action, ← same.space, ← same.seen, ← newRanges, ← same.ranges legal]
    cases dup : actionSeen (bodyAction g)
    · simp only [Bool.false_eq_true, if_false, rangeImageSpec]
      split
      · rfl
      · rename_i noSeen
        have field : countAt g.layout.space.base.toNat a.toNat ∨
            slotsAt g.layout.space.base.toNat (max (machineRanges g).length (selectedRanges g).length) a.toNat := by
          rcases wrote with ⟨_,seen⟩ | ⟨_,ct | ranges⟩
          · exact False.elim (noSeen seen)
          · exact Or.inl (countContains loaded ct)
          · have r := rangesContain loaded ranges
            exact Or.inr ⟨r.1, Nat.lt_of_lt_of_le r.2 (by
              unfold slotAddress
              have le := selectedSlots g
              omega)⟩
        have enc := memoryEncoding g'
        rw [← same.space, ← same.ranges legal] at enc
        rw [rangeImagesAgree _ _ _ _ _ _ (memoryEncoding g) enc field]
    · rw [dup] at wrote
      simp only [Bool.not_true, Bool.false_eq_true, false_and, or_false] at wrote
      have field := wrote.2
      change g.layout.seen.base.toNat ≤ a.toNat ∧ a.toNat < g.layout.seen.base.toNat + 8 at field
      simp [memoryAfter, field]
  · rw [if_neg legal] at data
    have wrote := writeLocated data touched outside
    simp at wrote

private theorem equal (os : OS) : Equal (requirements (model os)) := by
  have data := executionRefines os
  have rollback : Across (model os) (fun _ s _ _ t => Rollback (model os) s t) := by
    intro l s es cs t loaded run
    exact executionRollback loaded run
  have internal : Across (model os) (fun l _ es _ _ => ∀ e ∈ es,
      ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc) := by
    intro l s es cs t loaded run
    exact executionFetchBounds loaded run.2.2
  have safe := executionSafety os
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
    calleePreconditions := executionCallReady os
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

end Quic.RecvPN.X86_64
