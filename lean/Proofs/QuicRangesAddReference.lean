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

private theorem takeWhile_all {α : Type} (p : α → Bool) (xs : List α)
    (all : ∀ x ∈ xs, p x = true) : xs.takeWhile p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := all x (by simp)
    have tail : ∀ y ∈ xs, p y = true := fun y h => all y (by simp [h])
    simp [head, ih tail]

theorem exactSplice_append (entries : List Interval) (incoming : Interval)
    (earlier : ∀ r ∈ entries, r.stop < incoming.start) :
    exactSplice entries incoming = ⟨entries.length, entries.length, incoming⟩ := by
  unfold exactSplice
  rw [takeWhile_all _ _ (by simpa using earlier)]
  simp

private theorem byteAfter_append (mem : ByteMemory) (base count : Nat) (incoming : Interval) :
    let slot := RangesRemove.slotAddress base count
    (Splice.mk count count incoming).byteAfter mem base count = fun a =>
      if a = base then UInt8.ofNat (count+1)
      else if slot ≤ a ∧ a < slot + 8 then
        (EthLib.Base.ByteOrder.toLE 8 incoming.start.toNat).getD (a-slot) 0
      else if slot + 8 ≤ a ∧ a < slot + 16 then
        (EthLib.Base.ByteOrder.toLE 8 incoming.stop.toNat).getD (a-slot-8) 0
      else mem a := by
  dsimp only
  funext a
  have endSlot : RangesRemove.slotAddress base (count+1) =
      RangesRemove.slotAddress base count + 16 := by
    simp [RangesRemove.slotAddress]
    omega
  have newCount : count + count + 1 - count = count + 1 := by omega
  simp only [Splice.byteAfter, newCount, Nat.max_eq_right (Nat.le_succ count), endSlot]
  generalize RangesRemove.slotAddress base count = slot
  by_cases header : a = base
  · simp only [if_pos header]
  · simp only [if_neg header]
    by_cases before : a < slot
    · have notStart : ¬ (slot ≤ a ∧ a < slot + 8) := by omega
      have notStop : ¬ (slot + 8 ≤ a ∧ a < slot + 16) := by omega
      simp only [if_pos before, if_neg notStart, if_neg notStop]
    · simp only [if_neg before]
      by_cases starts : a < slot + 8
      · have inStart : slot ≤ a ∧ a < slot + 8 := by omega
        simp only [if_pos starts, if_pos inStart]
      · have notStart : ¬ (slot ≤ a ∧ a < slot + 8) := by omega
        simp only [if_neg starts, if_neg notStart]
        by_cases stops : a < slot + 16
        · have inStop : slot + 8 ≤ a ∧ a < slot + 16 := by omega
          simp only [if_pos stops, if_pos inStop]
        · have notStop : ¬ (slot + 8 ≤ a ∧ a < slot + 16) := by omega
          simp only [if_neg stops, if_neg notStop]

theorem reference_append (mem : ByteMemory) (base arg : Nat)
    (cap : RangesRemove.supportedCapacity (requestAt mem arg).capacity)
    (fits : RangesRemove.count mem base < (requestAt mem arg).capacity)
    (ordered : ¬ (requestAt mem arg).incoming.stop < (requestAt mem arg).incoming.start)
    (earlier : ∀ r ∈ active mem base, r.stop < (requestAt mem arg).incoming.start) :
    let count := RangesRemove.count mem base
    let slot := RangesRemove.slotAddress base count
    reference mem base arg = (0, fun a => if a = base then UInt8.ofNat (count+1)
      else if slot ≤ a ∧ a < slot + 8 then
        (EthLib.Base.ByteOrder.toLE 8 (requestAt mem arg).incoming.start.toNat).getD (a-slot) 0
      else if slot + 8 ≤ a ∧ a < slot + 16 then
        (EthLib.Base.ByteOrder.toLE 8 (requestAt mem arg).incoming.stop.toNat).getD (a-slot-8) 0
      else mem a) := by
  let count := RangesRemove.count mem base
  let slot := RangesRemove.slotAddress base count
  let req := requestAt mem arg
  have room : (active mem base).length < req.capacity := by rwa [active_length]
  have enough : ¬ req.capacity < (active mem base).length := Nat.not_lt_of_ge (Nat.le_of_lt room)
  have validCap : ¬ (req.capacity ≠ 4 ∧ req.capacity ≠ 6) := by
    rcases cap with h | h <;> simp [show req.capacity = _ from h]
  have planAppend : plan (active mem base) req = (0, some ⟨count, count, req.incoming⟩) := by
    unfold plan
    rw [if_neg (by exact fun h => h.elim validCap (fun h => h.elim enough ordered)),
      exactSplice_append _ _ earlier]
    have roomCount : RangesRemove.count mem base < req.capacity := fits
    simp [roomCount, active_length, count, req]
  unfold reference
  rw [planAppend]
  dsimp only
  exact congrArg (Prod.mk 0) (byteAfter_append mem base count req.incoming)

/-- A candidate strictly after the incoming interval makes the splice an insertion. -/
theorem exactSplice_gap (front rest : List Interval) (incoming : Interval)
    (earlier : ∀ r ∈ front, r.stop < incoming.start)
    (gap : ∀ r, rest.head? = some r → ¬ r.stop < incoming.start ∧ incoming.stop < r.start) :
    exactSplice (front ++ rest) incoming = ⟨front.length, front.length, incoming⟩ := by
  have take : (front ++ rest).takeWhile (fun r => decide (r.stop < incoming.start)) = front := by
    induction front with
    | nil =>
      cases rest with
      | nil => rfl
      | cons r more => simp [(gap r rfl).1]
    | cons r front ih =>
      have first := earlier r (by simp)
      have more : ∀ r ∈ front, r.stop < incoming.start := fun r h => earlier r (by simp [h])
      simp [first, ih more]
  have stop : rest.takeWhile (fun r => decide (r.start ≤ incoming.stop)) = [] := by
    cases rest with
    | nil => rfl
    | cons r more =>
      have later := (gap r rfl).2
      have beyond : ¬ r.start ≤ incoming.stop := by bv_omega
      simp [beyond]
  unfold exactSplice
  dsimp only
  rw [take, List.drop_left, stop]
  rfl

theorem reference_full_ack_gap (mem : ByteMemory) (base arg : Nat)
    (full : RangesRemove.count mem base = 6)
    (capacity : (requestAt mem arg).capacity = 6)
    (ordered : ¬ (requestAt mem arg).incoming.stop < (requestAt mem arg).incoming.start)
    (front rest : List Interval) (split : active mem base = front ++ rest)
    (earlier : ∀ r ∈ front, r.stop < (requestAt mem arg).incoming.start)
    (gap : ∀ r, rest.head? = some r →
      ¬ r.stop < (requestAt mem arg).incoming.start ∧ (requestAt mem arg).incoming.stop < r.start) :
    reference mem base arg = (1, mem) := by
  have count : (active mem base).length = 6 := (active_length mem base).trans full
  have exact : exactSplice (active mem base) (requestAt mem arg).incoming =
      ⟨front.length, front.length, (requestAt mem arg).incoming⟩ := by
    exact (congrArg (fun list => exactSplice list (requestAt mem arg).incoming) split).trans
      (exactSplice_gap front rest _ earlier gap)
  have planned : plan (active mem base) (requestAt mem arg) = (1, none) := by
    unfold plan
    simp only [count, capacity, ordered, exact, Nat.lt_irrefl,
      show ¬ (6 : Nat) ≠ 6 by decide, show ¬ (6 : Nat) = 4 by decide,
      and_false, or_false, if_false]
  unfold reference
  rw [planned]

end Quic.RangesAdd
