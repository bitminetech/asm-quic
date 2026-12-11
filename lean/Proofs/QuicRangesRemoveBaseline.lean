import Expected.QuicRangesRemoveBaseline
import Proofs.QuicPut24Contract

namespace Quic.RangesRemove.Registered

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

theorem word_within {r : Region} {off width : Nat} (fits : r.Valid) (bound : off + width ≤ r.size) :
    within r (r.base + BitVec.ofNat 64 off) width := by
  intro k hk
  rcases r with ⟨base, size⟩
  change off + width ≤ size at bound
  simp only [Region.Valid] at fits
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  have offFits : off < 2^64 := by omega
  have kFits : k < 2^64 := by omega
  rw [Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt kFits]
  rw [Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (show base.toNat + off + k < 2^64 by omega)]
  omega

theorem word_base {r : Region} {width : Nat} (fits : r.Valid) (bound : width ≤ r.size) : within r r.base width := by
  simpa using word_within (off := 0) fits (by simpa using bound)

theorem count_byte {s : Address} {cap : Nat} (fits : (Region.mk s (listSize cap)).Valid) :
    within ⟨s, listSize cap⟩ s 1 :=
  word_base fits (by change 1 ≤ listSize cap; unfold listSize; omega)

theorem word_slot {s : Address} {cap i half : Nat}
    (fits : (Region.mk s (listSize cap)).Valid) (slot : i < cap) (part : half ≤ 8) :
    within ⟨s, listSize cap⟩ (s + 8 + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 half) 8 := by
  have h := word_within (off := 8 + 16*i + half) (width := 8) fits
    (by change 8 + 16*i + half + 8 ≤ listSize cap; unfold listSize; omega)
  rw [BitVec.ofNat_add, BitVec.ofNat_add] at h
  simpa [BitVec.add_assoc] using h

theorem preceding_low (s : Address) (i : Nat) :
    s + 8 + BitVec.ofNat 64 (16*(i+1)) - 16 = s + 8 + BitVec.ofNat 64 (16*i) := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem preceding_high (s : Address) (i : Nat) :
    s + 8 + BitVec.ofNat 64 (16*(i+1)) - 8 = s + 8 + BitVec.ofNat 64 (16*i) + 8 := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

private theorem noWrite {p : Public} {a space : Nat} (old : ByteMemory)
    (observed : count old space = p.count) (h : ¬ Changed p space a) :
    byteAfter old space p.index p.capacity a = old a := by
  unfold byteAfter
  simp only [observed]
  by_cases valid : Valid p
  · have same : status p.count p.index p.capacity = 0 := if_pos valid
    rw [if_pos same]
    have count : a ≠ space := fun q => h ⟨valid, .inl q⟩
    have slots : ¬ (slotAddress space p.index ≤ a ∧ a < slotAddress space (p.count-1)) :=
      fun q => h ⟨valid, .inr q⟩
    rw [if_neg count, if_neg slots]
  · have neq : status p.count p.index p.capacity ≠ 0 := by
      rw [status, if_neg valid]
      decide
    rw [if_neg neq]

private theorem writeWithin (p : Public) (space a : Nat) : Widths p space a := by
  intro ⟨valid, locations⟩
  unfold Valid at valid
  rcases locations with rfl | slots
  · unfold listSize
    omega
  · unfold slotAddress listSize at *
    omega

private theorem writeValue {p : Public} {a space : Nat} (old : ByteMemory)
    (observed : count old space = p.count) (h : Changed p space a) :
    byteAfter old space p.index p.capacity a =
      if a = space then UInt8.ofNat (p.count-1) else old (a+16) := by
  obtain ⟨valid, touched⟩ := h
  have same : status p.count p.index p.capacity = 0 := if_pos valid
  unfold byteAfter
  simp only [observed, same, if_true]
  rcases touched with rfl | slots
  · simp
  · have n : a ≠ space := by unfold slotAddress at slots; omega
    rw [if_neg n, if_neg n, if_pos slots]

theorem baseline {profile : Profile} (m : Model profile)
    (observed : ∀ load s, count (m.inputBytes s) (m.stateAddress s) = (m.publicKey load s).count)
    (statusExact : Executions m fun load s t =>
      m.statusWord t = (status (m.publicKey load s).count (m.publicKey load s).index (m.publicKey load s).capacity).toBitVec)
    (bytesExact : ByteResult m)
    (abi : Executions m fun load s t => m.returned load s t)
    (bounded : Bounded m) (trace : PublicTrace m) (internal : Internal m) (data : DataBounds m) :
    Equal (requirements m) := by
  have rollback : Rollback m := by
    intro load s t en run rejected
    rw [bytesExact load s t en run]
    funext a
    exact noWrite _ (observed load s) (fun h => rejected h.1)
  have frame : Frame m := by
    intro load s t en run a
    refine ⟨writeWithin _ _ _, fun h => ?_⟩
    rw [bytesExact load s t en run]
    exact noWrite _ (observed load s) h
  have prior : (requirements m).priorContentsIndependent := by
    intro load s t en run a h
    rw [bytesExact load s t en run]
    exact writeValue _ (observed load s) h
  have enough : (requirements m).sufficientCapacity := by
    intro load s t en run
    rw [statusExact load s t en run]
    by_cases valid : Valid (m.publicKey load s)
    · rw [if_pos valid]
      change (status (m.publicKey load s).count (m.publicKey load s).index (m.publicKey load s).capacity).toBitVec = 0
      have zero : status (m.publicKey load s).count (m.publicKey load s).index (m.publicKey load s).capacity = 0 := if_pos valid
      rw [zero]
      rfl
    · rw [if_neg valid]
      have err : status (m.publicKey load s).count (m.publicKey load s).index (m.publicKey load s).capacity = 2 := if_neg valid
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

end Quic.RangesRemove.Registered
