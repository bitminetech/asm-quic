import Expected.QuicRangeRemoveBaseline
import Proofs.QuicPut24Contract

namespace Quic.RangeRemove.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile direct_target_after_slide)

theorem actions_none {Event : Type} (ordinary : List Address) (pc : Event → Address)
    (trace : List Event) (allowed : ∀ e ∈ trace, pc e ∈ ordinary) :
    actions ordinary pc trace = [] := by
  induction trace with
  | nil => rfl
  | cons e rest ih =>
    have here := allowed e (by simp)
    have later := ih (fun q h => allowed q (List.mem_cons_of_mem _ h))
    simp only [actions, List.filterMap_cons, if_pos here]
    exact later

theorem word_within {r : Region} {off : Nat} (fits : r.Valid) (bound : off + 8 ≤ r.size) :
    withinWord r (r.base + BitVec.ofNat 64 off) := by
  intro k hk
  rcases r with ⟨base, size⟩
  change off + 8 ≤ size at bound
  simp only [Region.Valid] at fits
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  have offFits : off < 2^64 := by omega
  have kFits : k < 2^64 := by omega
  rw [Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt kFits]
  rw [Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (show base.toNat + off + k < 2^64 by omega)]
  omega

theorem word_base {r : Region} (fits : r.Valid) (bound : 8 ≤ r.size) : withinWord r r.base := by
  simpa using word_within (off := 0) fits bound

theorem word_counter {s : Address} (fits : (Region.mk s spaceSize).Valid) :
    withinWord ⟨s, spaceSize⟩ (s+72) := word_within (off := 72) fits (by change 72 + 8 ≤ 496; decide)

theorem word_slot {s : Address} {i half : Nat}
    (fits : (Region.mk s spaceSize).Valid) (slot : i < 12) (part : half ≤ 8) :
    withinWord ⟨s, spaceSize⟩ (s + 80 + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 half) := by
  have h := word_within (off := 80 + 16*i + half) fits (by change 80 + 16*i + half + 8 ≤ 496; omega)
  rw [BitVec.ofNat_add, BitVec.ofNat_add] at h
  simpa [BitVec.add_assoc] using h

theorem preceding_low (s : Address) (i : Nat) :
    s + 80 + BitVec.ofNat 64 (16*(i+1)) - 16 = s + 80 + BitVec.ofNat 64 (16*i) := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem preceding_high (s : Address) (i : Nat) :
    s + 80 + BitVec.ofNat 64 (16*(i+1)) - 8 = s + 80 + BitVec.ofNat 64 (16*i) + 8 := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

private theorem noWrite {p : Public} {a space : Nat} (old : ByteMemory)
    (h : ¬ Changed p space a) :
    memoryAfter old space p.count p.index a = old a := by
  unfold memoryAfter
  by_cases valid : Valid p
  · have same : status p.count p.index = 0 := if_pos valid
    rw [if_pos same]
    have count : ¬ (space + countOffset ≤ a ∧ a < space + countOffset + 8) :=
      fun q => h ⟨valid, .inl q⟩
    have slots : ¬ (slotAddress space p.index ≤ a ∧ a < slotAddress space (p.count-1)) :=
      fun q => h ⟨valid, .inr q⟩
    rw [if_neg count, if_neg slots]
  · have denied : status p.count p.index ≠ 0 := by simp [status, Valid] at valid ⊢; exact valid
    rw [if_neg denied]

private theorem writeWithin (p : Public) (space a : Nat) : Widths p space a := by
  intro ⟨valid, locations⟩
  rcases locations with count | slots
  · unfold countOffset spaceSize at *
    omega
  · unfold slotAddress spaceSize at *
    unfold Valid capacity at valid
    omega

private theorem writeValue {p : Public} {a space : Nat} (old : ByteMemory)
    (h : Changed p space a) :
    memoryAfter old space p.count p.index a =
      if a < space + countOffset + 8 then
        UInt8.ofNat ((p.count-1) / 256 ^ (a-(space+countOffset)))
      else old (a+16) := by
  obtain ⟨valid, touched⟩ := h
  have same : status p.count p.index = 0 := if_pos valid
  unfold memoryAfter nextCount
  rw [if_pos same, if_pos same]
  rcases touched with words | slots
  · rw [if_pos words, if_pos words.2]
  · have after : ¬ a < space + countOffset + 8 := by
      unfold slotAddress countOffset at *
      omega
    rw [if_neg (fun h => after h.2), if_pos slots, if_neg after]

theorem baseline {profile : Profile} (m : Model profile)
    (statusExact : Executions m fun load s t =>
      m.statusWord t = (status (m.publicKey load s).count (m.publicKey load s).index).toBitVec)
    (bytesExact : ByteResult m)
    (abi : Executions m fun load s t => m.returned load s t)
    (bounded : Bounded m) (trace : PublicTrace m) (internal : Internal m) (data : DataBounds m) :
    Equal (requirements m) := by
  have rollback : Rollback m := by
    intro load s t en run rejected
    rw [bytesExact load s t en run]
    funext a
    exact noWrite _ (fun h => rejected h.1)
  have frame : Frame m := by
    intro load s t en run a
    refine ⟨writeWithin _ _ _, fun h => ?_⟩
    rw [bytesExact load s t en run]
    exact noWrite _ h
  have prior : (requirements m).priorContentsIndependent := by
    intro load s t en run a h
    rw [bytesExact load s t en run]
    exact writeValue _ h
  have enough : (requirements m).sufficientCapacity := by
    intro load s t en run
    rw [statusExact load s t en run]
    by_cases valid : Valid (m.publicKey load s)
    · rw [if_pos valid]
      change (status (m.publicKey load s).count (m.publicKey load s).index).toBitVec = 0
      have zero : status (m.publicKey load s).count (m.publicKey load s).index = 0 := if_pos valid
      rw [zero]
      rfl
    · rw [if_neg valid]
      have err : status (m.publicKey load s).count (m.publicKey load s).index = 2 := if_neg valid
      rw [err]
      rfl
  have time : PublicTime m := by
    intro load other s t en er eq charge cost
    rw [trace load other s t en er eq]
  exact
    { referenceStatus := statusExact
      sufficientCapacity := enough
      referenceOutput := bytesExact
      priorContentsIndependent := prior
      rollback := rollback
      commitPropagation := ⟨rollback, bytesExact⟩
      memoryBounds := ⟨frame, data⟩
      resourceOwnership := ⟨⟨frame, data⟩, internal⟩
      lifetime := ⟨bounded, internal⟩
      noBorrowedPendingAccess := internal
      cancellationSafety := internal
      noDoubleRelease := internal
      transferredObligations := internal
      calleePreconditions := internal
      callingConvention := ⟨direct_target_after_slide _, abi⟩
      concurrency := ⟨⟨frame, data⟩, internal⟩
      memoryOrdering := internal
      terminationAndBounds := bounded
      progressAssumptions := ⟨bounded, internal⟩
      confidentialityClassification := ⟨bytesExact, frame⟩
      publicControlAndAddresses := trace
      callerConfidentialityObligations := trace
      timingModel := time
      permittedDisclosure := ⟨bytesExact, frame⟩
      otherTimingClaims := time
      interactionReference := internal
      effectPaths := ⟨rollback, internal⟩
      queuedOwnership := internal
      integrationClaims := internal }

end Quic.RangeRemove.Registered
