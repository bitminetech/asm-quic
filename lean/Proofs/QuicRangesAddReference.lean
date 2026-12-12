import Reference.QuicRangesAdd

namespace Quic.RangesAdd

private theorem takeWhile_bound {α : Type} (predicate : α → Bool) (entries : List α) :
    (entries.takeWhile predicate).length ≤ entries.length := by
  induction entries with
  | nil => simp
  | cons pivot rest ih =>
    simp only [List.takeWhile_cons]
    split <;> simp_all

/-- A splice found by the interval specification only names original slots. -/
theorem exactSplice_bounds (entries : List Interval) (incoming : Interval) :
    (exactSplice entries incoming).first ≤ (exactSplice entries incoming).past ∧
      (exactSplice entries incoming).past ≤ entries.length := by
  unfold exactSplice
  dsimp
  have h₁ := takeWhile_bound
    (fun (r : Interval) => decide (r.stop < incoming.start)) entries
  have h₂ := takeWhile_bound
    (fun (r : Interval) => decide (r.start ≤ incoming.stop))
    (entries.drop (entries.takeWhile (fun r => decide (r.stop < incoming.start))).length)
  rw [List.length_drop] at h₂
  omega

theorem splice_count (splice : Splice) (entries : List Interval)
    (order : splice.first ≤ splice.past) (ends : splice.past ≤ entries.length) :
    (splice.apply entries).length = entries.length + splice.first + 1 - splice.past := by
  simp [Splice.apply, List.length_take, List.length_drop, Nat.min_eq_left (by omega : splice.first ≤ entries.length)]
  omega

/-- Unused bytes outside the previously and newly active slots, including the
    seven metadata bytes, are independent of the splice. -/
theorem splice_preserves_header (splice : Splice) (memory : ByteMemory)
    (base count address : Nat) (afterCount : base < address) (header : address < base + 8) :
    splice.byteAfter memory base count address = memory address := by
  have earlier : address < RangesRemove.slotAddress base splice.first := by
    unfold RangesRemove.slotAddress
    omega
  simp [Splice.byteAfter, Nat.ne_of_gt afterCount, earlier]

theorem splice_preserves_outside (splice : Splice) (memory : ByteMemory)
    (base count capacity address : Nat)
    (oldFits : count ≤ capacity)
    (newFits : count + splice.first + 1 - splice.past ≤ capacity)
    (position : splice.first < capacity)
    (outside : address < base ∨ base + RangesRemove.listSize capacity ≤ address) :
    splice.byteAfter memory base count address = memory address := by
  rcases outside with before | after
  · have earlier : address < RangesRemove.slotAddress base splice.first := by
      unfold RangesRemove.slotAddress
      omega
    simp [Splice.byteAfter, Nat.ne_of_lt before, earlier]
  · unfold RangesRemove.listSize at after
    have afterPair : RangesRemove.slotAddress base splice.first + 16 ≤ address := by
      unfold RangesRemove.slotAddress
      omega
    have afterSlots :
        RangesRemove.slotAddress base (max count (count + splice.first + 1 - splice.past)) ≤ address := by
      unfold RangesRemove.slotAddress
      rw [Nat.max_def]
      split <;> omega
    simp only [Splice.byteAfter, if_neg (by omega : address ≠ base),
      if_neg (by omega : ¬ address < RangesRemove.slotAddress base splice.first),
      if_neg (by omega : ¬ address < RangesRemove.slotAddress base splice.first + 8),
      if_neg (by omega : ¬ address < RangesRemove.slotAddress base splice.first + 16),
      if_neg (Nat.not_lt.mpr afterSlots)]

theorem coverLossGap_bounds (entries : List Interval) (splice : Splice)
    (nonempty : 0 < entries.length) :
    (coverLossGap entries splice).first < (coverLossGap entries splice).past ∧
      (coverLossGap entries splice).past = entries.length := by
  cases entries with
  | nil => simp at nonempty
  | cons first tail =>
    unfold coverLossGap
    simp only [List.getLast?_cons]
    change min splice.first tail.length < tail.length + 1 ∧ True
    exact ⟨Nat.lt_succ_of_le (Nat.min_le_right ..), trivial⟩

def PlanResultValid (count capacity : Nat) (result : UInt64 × Option Splice) : Prop :=
  match result with
  | (status, none) => status = 1 ∨ status = 2
  | (status, some splice) =>
    status = 0 ∧ count ≤ capacity ∧ splice.first ≤ splice.past ∧ splice.past ≤ count ∧
      splice.first < capacity ∧ count + splice.first + 1 - splice.past ≤ capacity

theorem plan_sound (entries : List Interval) (request : Request) :
    PlanResultValid entries.length request.capacity (plan entries request) := by
  unfold PlanResultValid
  by_cases invalid : (request.capacity ≠ 4 ∧ request.capacity ≠ 6) ∨
      request.capacity < entries.length ∨ request.incoming.stop < request.incoming.start
  · simp [plan, invalid]
  · have fits : entries.length ≤ request.capacity := by
      exact Nat.le_of_not_gt (fun tooMany => invalid (Or.inr (Or.inl tooMany)))
    have bounds := exactSplice_bounds entries request.incoming
    by_cases exactFits :
        (exactSplice entries request.incoming).first < (exactSplice entries request.incoming).past ∨
          entries.length < request.capacity
    ·
      simp only [plan, if_neg invalid, if_pos exactFits]
      rcases bounds with ⟨boundFirst, boundPast⟩
      rcases exactFits with overlap | spare <;> refine ⟨trivial, fits, boundFirst, boundPast, ?_, ?_⟩ <;> omega
    ·
      have eqCap : entries.length = request.capacity := by
        exact Nat.le_antisymm fits (Nat.le_of_not_gt (fun spare => exactFits (Or.inr spare)))
      by_cases loss : request.capacity = 4
      · simp only [plan, if_neg invalid, if_neg exactFits, if_pos loss]
        have nonempty : 0 < entries.length := by omega
        obtain ⟨strict, past⟩ := coverLossGap_bounds entries (exactSplice entries request.incoming) nonempty
        refine ⟨trivial, fits, ?_, ?_, ?_, ?_⟩ <;> omega
      · simp only [plan, if_neg invalid, if_neg exactFits, if_neg loss]
        exact Or.inl trivial

theorem active_length (mem : ByteMemory) (base : Nat) :
    (active mem base).length = RangesRemove.count mem base := by
  simp [active]

attribute [local irreducible] plan


theorem reference_rollback (mem : ByteMemory) (base request : Nat)
    (fail : (reference mem base request).1 ≠ 0) :
    (reference mem base request).2 = mem := by
  have sound := plan_sound (active mem base) (requestAt mem request)
  unfold reference at fail ⊢
  generalize plan (active mem base) (requestAt mem request) = result at fail sound ⊢
  obtain ⟨status, splice⟩ := result
  cases splice with
  | none => rfl
  | some splice =>
    unfold PlanResultValid at sound
    exact False.elim (fail sound.1)

theorem reference_frame (mem : ByteMemory) (base request address : Nat)
    (outside : address < base ∨ base + RangesRemove.listSize (requestAt mem request).capacity ≤ address) :
    (reference mem base request).2 address = mem address := by
  have sound := plan_sound (active mem base) (requestAt mem request)
  unfold reference
  generalize plan (active mem base) (requestAt mem request) = result at sound ⊢
  obtain ⟨status, splice⟩ := result
  cases splice with
  | none => rfl
  | some splice =>
    simp only [PlanResultValid, active_length] at sound
    exact splice_preserves_outside splice mem base (RangesRemove.count mem base)
      (requestAt mem request).capacity address sound.2.1 sound.2.2.2.2.2 sound.2.2.2.2.1 outside

end Quic.RangesAdd
