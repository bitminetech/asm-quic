import Expected.QuicRingTidyContract

namespace Quic.RingTidy

private theorem advanceHead_eq {capacity head : Nat} (range : head < capacity) :
    advanceHead capacity head = (head + 1) % capacity := by
  unfold advanceHead
  split
  · rename_i wraps
    rw [wraps, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem slot_advance {capacity head : Nat} (range : head < capacity) (i : Nat) :
    slot capacity (advanceHead capacity head) i = slot capacity head (i + 1) := by
  simp only [slot, advanceHead_eq range, Nat.mod_add_mod]
  congr 1
  omega

private theorem prefix_shift (left right : Nat → Bool) (eq : ∀ i, left (i + 1) = right i)
    (start count : Nat) :
    retiredPrefix left (start + 1) count = retiredPrefix right start count := by
  induction count generalizing start with
  | zero => simp [retiredPrefix]
  | succ n ih =>
    simp only [retiredPrefix, eq]
    rw [show start + 1 + 1 = (start + 1) + 1 from rfl, ih]

private theorem removed_le (live : Nat → Bool) (index count : Nat) :
    retiredPrefix live index count ≤ count := by
  induction count generalizing index with
  | zero => simp [retiredPrefix]
  | succ n ih =>
    simp only [retiredPrefix]
    split
    · omega
    · have := ih (index + 1)
      omega

private theorem removed_succ (live : Nat → Bool) {capacity head : Nat}
    (range : head < capacity) (count : Nat) (retired : live head = false) :
    removed live capacity head (count + 1) =
      1 + removed live capacity (advanceHead capacity head) count := by
  simp only [removed, retiredPrefix, slot, Nat.add_zero, Nat.mod_eq_of_lt range,
    retired, Bool.false_eq_true, ↓reduceIte]
  congr 1
  change retiredPrefix (fun i => live (slot capacity head i)) (0 + 1) count =
    retiredPrefix (fun i => live (slot capacity (advanceHead capacity head) i)) 0 count
  exact prefix_shift (fun i => live (slot capacity head i))
    (fun i => live (slot capacity (advanceHead capacity head) i))
    (fun i => congrArg live (slot_advance range i).symm) 0 count

theorem scan_matches_reference : ScanExpected := by
  intro live capacity head count range
  induction count generalizing head with
  | zero =>
    simp [scan, nextHead, nextCount, removed, retiredPrefix, slot, Nat.mod_eq_of_lt range, range]
  | succ n ih =>
    by_cases headLive : live head = true
    · simp [scan, nextHead, nextCount, removed, retiredPrefix, slot,
        Nat.mod_eq_of_lt range, range, headLive]
    have headRetired : live head = false := by simpa using headLive
    have advanced : advanceHead capacity head < capacity := by
      rw [advanceHead_eq range]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨tailHead, tailCount, staysInRing, remaining, readCount, safeReads, stopped⟩ :=
      ih (advanceHead capacity head) advanced
    simp only [scan, headRetired, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, staysInRing, ?_, by simpa using readCount, ?_, stopped⟩
    · rw [tailHead]
      unfold nextHead
      rw [removed_succ live range n headRetired, slot_advance range]
      congr 1
      omega
    · rw [tailCount]
      unfold nextCount
      rw [removed_succ live range n headRetired]
      omega
    · exact Nat.le_trans remaining (Nat.le_succ n)
    · intro i member
      rcases List.mem_cons.mp member with same | later
      · simpa [same] using range
      · exact safeReads i later

theorem byte_effects : ByteEffectsExpected := by
  intro mem metadata records metadataExtent recordsExtent layout
  obtain ⟨resultHead, resultCount, _, _, _, safeReads, _⟩ :=
    scan_matches_reference (liveAt mem records) _ _ _ layout.headBound
  have frame (a : Nat) (outside : a < metadata + 8 ∨ metadata + 24 ≤ a) :
      memoryAfter mem metadata records a = mem a := by
    have head : ¬ (metadata + 8 ≤ a ∧ a < metadata + 8 + 8) := by omega
    have count : ¬ (metadata + 16 ≤ a ∧ a < metadata + 16 + 8) := by omega
    simp [memoryAfter, storeWord, head, count]
  refine ⟨?_, frame, ?_, ?_⟩
  · rw [resultHead, resultCount]
    rfl
  · intro a start finish
    apply frame
    have := layout.disjoint
    have := layout.metadataRoom
    omega
  · intro i read
    have inside := safeReads i read
    have room := layout.recordsRoom
    simp only [recordSize, infoOffset] at room ⊢
    omega

end Quic.RingTidy
