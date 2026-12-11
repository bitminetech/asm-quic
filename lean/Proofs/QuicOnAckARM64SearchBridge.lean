import Proofs.QuicOnAckARM64Search
import Reference.QuicOnAck

namespace Quic.OnAck.ARM64

open Arm64

/-- The machine scan reports existence of a containing range, in the full
suffix, and stops at its earliest containing range. -/
theorem firstRange_spec (m : Memory) (a pn : Word) (start fuel i : Nat) :
    firstRange m a pn start fuel = some i ↔
      (start ≤ i ∧ i < start + fuel) ∧ rangeContains m (rangeAddress a i) pn = true ∧
        ∀ j, start ≤ j → j < i → rangeContains m (rangeAddress a j) pn = false := by
  induction fuel generalizing start with
  | zero =>
    simp only [firstRange, Nat.add_zero, reduceCtorEq, false_iff]
    intro h
    omega
  | succ n ih =>
    unfold firstRange
    split
    next present =>
      constructor
      · intro eq
        have : start = i := Option.some.inj eq
        subst i
        exact ⟨⟨by omega, by omega⟩, present, fun _ lo hi => by omega⟩
      · intro ⟨bounds, _, earliest⟩
        by_cases eq : start = i
        · rw [eq]
        · have impossible := earliest start (by omega) (by omega)
          simp [present] at impossible
    next missing =>
      rw [ih]
      have notPresent : rangeContains m (rangeAddress a start) pn = false :=
        Bool.eq_false_iff.mpr missing
      constructor
      · intro ⟨⟨lo, hi⟩, hit, earliest⟩
        refine ⟨⟨by omega, by omega⟩, hit, ?_⟩
        intro j jlo jhi
        by_cases eq : j = start
        · simpa [eq] using notPresent
        · exact earliest j (by omega) jhi
      · intro ⟨⟨lo, hi⟩, hit, earliest⟩
        have gt : start < i := by
          by_cases eq : i = start
          · simp [eq, notPresent] at hit
          · omega
        exact ⟨⟨by omega, by omega⟩, hit, fun j jlo jhi => earliest j (by omega) jhi⟩

theorem firstRange_some_iff (m : Memory) (a pn : Word) (start fuel : Nat) :
    (firstRange m a pn start fuel).isSome = true ↔
      ∃ i, start ≤ i ∧ i < start + fuel ∧ rangeContains m (rangeAddress a i) pn = true := by
  induction fuel generalizing start with
  | zero =>
    simp only [firstRange, Option.isSome_none, Bool.false_eq_true, Nat.add_zero, false_iff]
    rintro ⟨i, lo, hi, _⟩
    omega
  | succ n ih =>
    unfold firstRange
    split
    next found =>
      simp only [Option.isSome_some, true_iff]
      exact ⟨start, by omega, by omega, found⟩
    next missing =>
      rw [ih]
      constructor
      · rintro ⟨i, lo, hi, hit⟩
        exact ⟨i, by omega, by omega, hit⟩
      · rintro ⟨i, lo, hi, hit⟩
        have ne : i ≠ start := by
          intro eq
          rw [eq] at hit
          exact missing hit
        exact ⟨i, by omega, by omega, hit⟩

def decodeRanges (m : Memory) (a : Word) (count : Nat) : List Quic.OnAck.Range :=
  (List.range count).map fun i =>
    let p := rangeAddress a i
    ⟨(m.read64 p).toNat, (m.read64 (p + 8)).toNat⟩

theorem firstRange_matches_ack (m : Memory) (a pn : Word) (count space : Nat)
    (delay : Word) :
    (firstRange m a pn 0 count).isSome =
      (Ack.mk space (decodeRanges m a count) delay).covers space pn.toNat := by
  apply Bool.eq_iff_iff.mpr
  rw [firstRange_some_iff]
  simp [Ack.covers, decodeRanges, Range.contains, rangeContains]

theorem historyMatch_matches_ack (s : Arm64.State) (delay : Word) :
    historyMatch s =
      (Ack.mk (reg s 20#5).toNat (decodeRanges s.mem (reg s 21#5) (reg s 22#5).toNat) delay).covers
        (historyRowSpace s).toNat (s.mem.read64 (reg s 9#5)).toNat := by
  have sameSpace : (historyRowSpace s = reg s 20#5) ↔
      (historyRowSpace s).toNat = (reg s 20#5).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  unfold historyMatch
  rw [firstRange_matches_ack _ _ _ _ (reg s 20#5).toNat delay]
  by_cases same : historyRowSpace s = reg s 20#5
  · simp [same]
  · have distinct := mt sameSpace.mpr same
    have reverse : (reg s 20#5).toNat ≠ (historyRowSpace s).toNat := Ne.symm distinct
    simp [same, Ack.covers, reverse]

theorem recordMatches_matches_ack (s : Arm64.State) (delay : Word) :
    recordMatches s = ((recordInfo s &&& 0x1000000#64 != 0#64) &&
      (Ack.mk (reg s 20#5).toNat (decodeRanges s.mem (reg s 21#5) (reg s 22#5).toNat) delay).covers
        (recordSpace (recordInfo s)).toNat (s.mem.read64 (reg s 0#5)).toNat) := by
  have sameSpace : (recordSpace (recordInfo s) = reg s 20#5) ↔
      (recordSpace (recordInfo s)).toNat = (reg s 20#5).toNat :=
    ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  unfold recordMatches
  rw [firstRange_matches_ack _ _ _ _ (reg s 20#5).toNat delay]
  by_cases same : recordSpace (recordInfo s) = reg s 20#5
  · by_cases dead : recordInfo s &&& 0x1000000#64 = 0#64 <;> simp [same, dead, bne]
  · have reverse : (reg s 20#5).toNat ≠ (recordSpace (recordInfo s)).toNat :=
      Ne.symm (mt sameSpace.mpr same)
    simp [same, Ack.covers, reverse]

theorem markHistory_preserves_ranges (space ranges count row : Word) (fuel : Nat) (m : Memory)
    (apart : ∀ i < count.toNat, ∀ half < 2, ∀ j < fuel, ∀ k < 8, ∀ l < 8,
      rangeAddress ranges i + BitVec.ofNat 64 (8 * half) + BitVec.ofNat 64 k ≠
        row + BitVec.ofNat 64 (24 * j) + 16#64 + BitVec.ofNat 64 l) :
    decodeRanges (markHistory space ranges count fuel row m) ranges count.toNat =
      decodeRanges m ranges count.toNat := by
  unfold decodeRanges
  apply List.map_congr_left
  intro i inside
  have bound : i < count.toNat := List.mem_range.mp inside
  have h₀ := markHistory_preserves_read64 space ranges count fuel row (rangeAddress ranges i) m
    (by simpa using apart i bound 0 (by decide))
  have h₁ := markHistory_preserves_read64 space ranges count fuel row (rangeAddress ranges i + 8#64) m
    (apart i bound 1 (by decide))
  change Range.mk ((markHistory space ranges count fuel row m).read64 (rangeAddress ranges i)).toNat
      ((markHistory space ranges count fuel row m).read64 (rangeAddress ranges i + 8#64)).toNat = _
  rw [h₀, h₁]
  rfl

end Quic.OnAck.ARM64
