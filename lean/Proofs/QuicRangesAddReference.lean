import Proofs.QuicRangesAddByteOrder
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

/-- Exact insertion writes the selected interval and shifts the original suffix up one slot. -/
theorem reference_insert (mem : ByteMemory) (base arg : Nat)
    (cap : RangesRemove.supportedCapacity (requestAt mem arg).capacity)
    (fits : RangesRemove.count mem base < (requestAt mem arg).capacity)
    (ordered : ¬ (requestAt mem arg).incoming.stop < (requestAt mem arg).incoming.start)
    (front rest : List Interval) (split : active mem base = front ++ rest)
    (earlier : ∀ r ∈ front, r.stop < (requestAt mem arg).incoming.start)
    (gap : ∀ r, rest.head? = some r →
      ¬ r.stop < (requestAt mem arg).incoming.start ∧ (requestAt mem arg).incoming.stop < r.start) :
    let count := RangesRemove.count mem base
    let slot := RangesRemove.slotAddress base front.length
    let req := requestAt mem arg
    reference mem base arg = (0, fun a => if a = base then UInt8.ofNat (count+1)
      else if slot ≤ a ∧ a < slot + 8 then
        (EthLib.Base.ByteOrder.toLE 8 req.incoming.start.toNat).getD (a-slot) 0
      else if slot + 8 ≤ a ∧ a < slot + 16 then
        (EthLib.Base.ByteOrder.toLE 8 req.incoming.stop.toNat).getD (a-slot-8) 0
      else if slot + 16 ≤ a ∧ a < RangesRemove.slotAddress base (count + 1) then mem (a-16)
      else mem a) := by
  let count := RangesRemove.count mem base
  let i := front.length
  let slot := RangesRemove.slotAddress base i
  let req := requestAt mem arg
  have length : (active mem base).length = count := active_length mem base
  have beforeEnd : i ≤ count := by
    rw [split, List.length_append] at length
    have eq : i + rest.length = count := length
    omega
  have room : (active mem base).length < req.capacity := length.symm ▸ fits
  have validCap : ¬ (req.capacity ≠ 4 ∧ req.capacity ≠ 6) := by
    rcases cap with h | h <;> simp [show req.capacity = _ from h]
  have exact : exactSplice (active mem base) req.incoming = ⟨i, i, req.incoming⟩ :=
    (congrArg (fun list => exactSplice list req.incoming) split).trans
      (exactSplice_gap front rest _ earlier gap)
  have planInsert : plan (active mem base) req = (0, some ⟨i, i, req.incoming⟩) := by
    unfold plan
    have legal : ¬ ((req.capacity ≠ 4 ∧ req.capacity ≠ 6) ∨
        req.capacity < (active mem base).length ∨ req.incoming.stop < req.incoming.start) :=
      fun h => h.elim validCap (fun fields => fields.elim (Nat.not_lt_of_ge (Nat.le_of_lt room)) ordered)
    rw [if_neg legal, exact]
    simp only [room, or_true, if_true]
  unfold reference
  rw [planInsert]
  dsimp only
  apply congrArg (Prod.mk 0)
  funext a
  have newCount : count + i + 1 - i = count + 1 := by omega
  have maxCount : max count (count + 1) = count + 1 := by omega
  unfold Splice.byteAfter
  dsimp only
  simp only [if_true]
  change (if a = base then UInt8.ofNat (count + i + 1 - i)
      else if a < slot then mem a
      else if a < slot + 8 then (EthLib.Base.ByteOrder.toLE 8 req.incoming.start.toNat).getD (a-slot) 0
      else if a < slot + 16 then (EthLib.Base.ByteOrder.toLE 8 req.incoming.stop.toNat).getD (a-slot-8) 0
      else if a < RangesRemove.slotAddress base (max count (count+i+1-i)) then
        mem (RangesRemove.slotAddress base ((a-base-8)/16-1) + (a-base-8)%16)
      else mem a) =
    (if a = base then UInt8.ofNat (count+1)
      else if slot ≤ a ∧ a < slot + 8 then (EthLib.Base.ByteOrder.toLE 8 req.incoming.start.toNat).getD (a-slot) 0
      else if slot + 8 ≤ a ∧ a < slot + 16 then (EthLib.Base.ByteOrder.toLE 8 req.incoming.stop.toNat).getD (a-slot-8) 0
      else if slot + 16 ≤ a ∧ a < RangesRemove.slotAddress base (count+1) then mem (a-16)
      else mem a)
  rw [newCount, maxCount]
  by_cases countAddr : a = base
  · simp [countAddr]
  · by_cases left : a < slot
    · have h1 : ¬ (slot ≤ a ∧ a < slot + 8) := by omega
      have h2 : ¬ (slot + 8 ≤ a ∧ a < slot + 16) := by omega
      have h3 : ¬ (slot + 16 ≤ a ∧ a < RangesRemove.slotAddress base (count+1)) := by omega
      simp only [if_neg countAddr, if_pos left, if_neg h1, if_neg h2, if_neg h3]
    · by_cases low : a < slot + 8
      · have h : slot ≤ a ∧ a < slot + 8 := by omega
        simp only [if_neg countAddr, if_neg left, if_pos low, if_pos h]
      · by_cases high : a < slot + 16
        · have h : slot + 8 ≤ a ∧ a < slot + 16 := by omega
          have miss : ¬ (slot ≤ a ∧ a < slot + 8) := by omega
          simp only [if_neg countAddr, if_neg left, if_neg low, if_pos high, if_neg miss, if_pos h]
        · have miss1 : ¬ (slot ≤ a ∧ a < slot + 8) := by omega
          have miss2 : ¬ (slot + 8 ≤ a ∧ a < slot + 16) := by omega
          by_cases inside : a < RangesRemove.slotAddress base (count + 1)
          · have h : slot + 16 ≤ a ∧ a < RangesRemove.slotAddress base (count+1) := by omega
            simp only [if_neg countAddr, if_neg left, if_neg low, if_neg high, if_pos inside,
              if_neg miss1, if_neg miss2, if_pos h]
            apply congrArg mem
            have lower : base + 8 + 16 ≤ a := by
              dsimp [slot, RangesRemove.slotAddress] at high
              omega
            unfold RangesRemove.slotAddress
            omega
          · have h : ¬ (slot + 16 ≤ a ∧ a < RangesRemove.slotAddress base (count+1)) := by omega
            simp only [if_neg countAddr, if_neg left, if_neg low, if_neg high, if_neg inside,
              if_neg miss1, if_neg miss2, if_neg h]

/-- A nonempty splice compacts the survivors and duplicates the original last slot in its vacated tail. -/
theorem byteAfter_compact (mem : ByteMemory) (base count : Nat) (splice : Splice)
    (inside : splice.first < splice.past ∧ splice.past ≤ count) :
    let slot := RangesRemove.slotAddress base splice.first
    let target := RangesRemove.slotAddress base (splice.first + 1)
    let source := RangesRemove.slotAddress base splice.past
    let edge := RangesRemove.slotAddress base count
    splice.byteAfter mem base count = fun a =>
      if a = base then UInt8.ofNat (count + splice.first + 1 - splice.past)
      else if slot ≤ a ∧ a < slot + 8 then
        (EthLib.Base.ByteOrder.toLE 8 splice.interval.start.toNat).getD (a-slot) 0
      else if slot + 8 ≤ a ∧ a < slot + 16 then
        (EthLib.Base.ByteOrder.toLE 8 splice.interval.stop.toNat).getD (a-slot-8) 0
      else if target ≤ a ∧ a < edge then
        mem (min (source + 16 * ((a-target)/16)) (edge-16) + (a-target)%16)
      else mem a := by
  let slot := RangesRemove.slotAddress base splice.first
  let target := RangesRemove.slotAddress base (splice.first + 1)
  let source := RangesRemove.slotAddress base splice.past
  let edge := RangesRemove.slotAddress base count
  have maxCount : max count (count + splice.first + 1 - splice.past) = count := by omega
  have targetEq : target = slot + 16 := by simp [target, slot, RangesRemove.slotAddress]; omega
  funext a
  unfold Splice.byteAfter
  dsimp only
  rw [maxCount, if_neg (show splice.past ≠ splice.first by omega)]
  change (if a = base then UInt8.ofNat (count + splice.first + 1 - splice.past)
      else if a < slot then mem a
      else if a < slot + 8 then
        (EthLib.Base.ByteOrder.toLE 8 splice.interval.start.toNat).getD (a-slot) 0
      else if a < slot + 16 then
        (EthLib.Base.ByteOrder.toLE 8 splice.interval.stop.toNat).getD (a-slot-8) 0
      else if a < edge then
        mem (RangesRemove.slotAddress base (min ((a-base-8)/16 + (splice.past-splice.first-1)) (count-1)) +
          (a-base-8)%16)
      else mem a) =
    (if a = base then UInt8.ofNat (count + splice.first + 1 - splice.past)
      else if slot ≤ a ∧ a < slot + 8 then
        (EthLib.Base.ByteOrder.toLE 8 splice.interval.start.toNat).getD (a-slot) 0
      else if slot + 8 ≤ a ∧ a < slot + 16 then
        (EthLib.Base.ByteOrder.toLE 8 splice.interval.stop.toNat).getD (a-slot-8) 0
      else if target ≤ a ∧ a < edge then
        mem (min (source + 16 * ((a-target)/16)) (edge-16) + (a-target)%16)
      else mem a)
  by_cases header : a = base
  · rw [if_pos header, if_pos header]
  · rw [if_neg header, if_neg header]
    by_cases right : slot ≤ a
    · have noEarly : ¬ a < slot := by omega
      rw [if_neg noEarly]
      by_cases lo : a < slot + 8
      · rw [if_pos lo, if_pos ⟨right, lo⟩]
      · rw [if_neg lo, if_neg (show ¬ (slot ≤ a ∧ a < slot + 8) by omega)]
        by_cases hi : a < slot + 16
        · rw [if_pos hi, if_pos (show slot + 8 ≤ a ∧ a < slot + 16 by omega)]
        · rw [if_neg hi, if_neg (show ¬ (slot + 8 ≤ a ∧ a < slot + 16) by omega)]
          by_cases written : a < edge
          · rw [if_pos written, if_pos (show target ≤ a ∧ a < edge by omega)]
            apply congrArg mem
            dsimp [target, source, edge, RangesRemove.slotAddress] at *
            have q : (a - base - 8) / 16 + (splice.past - splice.first - 1) =
                splice.past + (a - (base + 8 + 16*(splice.first+1))) / 16 := by omega
            have r : (a - base - 8) % 16 = (a - (base + 8 + 16*(splice.first+1))) % 16 := by omega
            rw [q, r]
            simp only [Nat.min_def]
            split <;> split <;> omega
          · rw [if_neg written, if_neg (show ¬ (target ≤ a ∧ a < edge) by omega)]
    · rw [if_pos (show a < slot by omega), if_neg (show ¬ (slot ≤ a ∧ a < slot + 8) by omega),
        if_neg (show ¬ (slot + 8 ≤ a ∧ a < slot + 16) by omega),
        if_neg (show ¬ (target ≤ a ∧ a < edge) by omega)]

/-- Rejected inputs do not require reading active slots to determine the reference status. -/
theorem reference_status_public (before other : ByteMemory) (base arg : Nat)
    (request : requestAt other arg = requestAt before arg)
    (count : RangesRemove.count before base = RangesRemove.count other base)
    (rows : RangesRemove.supportedCapacity (requestAt before arg).capacity →
      RangesRemove.count before base ≤ (requestAt before arg).capacity →
      active before base = active other base) :
    (reference before base arg).1 = (reference other base arg).1 := by
  change (plan (active before base) (requestAt before arg)).1 =
    (plan (active other base) (requestAt other arg)).1
  rw [request]
  by_cases cap : RangesRemove.supportedCapacity (requestAt before arg).capacity
  · by_cases fit : RangesRemove.count before base ≤ (requestAt before arg).capacity
    · rw [rows cap fit]
    · have tooMany : (requestAt before arg).capacity < RangesRemove.count before base := by omega
      simp [plan, active_length, ← count, tooMany]
  · have unsupported : (requestAt before arg).capacity ≠ 4 ∧
        (requestAt before arg).capacity ≠ 6 := by
      change ¬ ((requestAt before arg).capacity = 4 ∨ (requestAt before arg).capacity = 6) at cap
      exact ⟨fun h => cap (.inl h), fun h => cap (.inr h)⟩
    simp [plan, unsupported.1, unsupported.2]

/-- The splice publishes its replacement's endpoints in the selected slot. -/
theorem entryAt_splice_replacement (mem : ByteMemory) (base count : Nat) (splice : Splice) :
    entryAt (splice.byteAfter mem base count) (RangesRemove.slotAddress base splice.first) =
      splice.interval := by
  let addr := RangesRemove.slotAddress base splice.first
  have lower : readWord (splice.byteAfter mem base count) addr = splice.interval.start := by
    apply readWord_written
    intro i hi
    change splice.byteAfter mem base count (addr + i) = _
    unfold Splice.byteAfter
    have distinct : addr + i ≠ base := by simp [addr, RangesRemove.slotAddress]; omega
    rw [if_neg distinct, if_neg (by change ¬ (addr + i < addr); omega),
      if_pos (by change addr + i < addr + 8; omega)]
    congr 1
    omega
  have upper : readWord (splice.byteAfter mem base count) (addr + 8) = splice.interval.stop := by
    apply readWord_written
    intro i hi
    change splice.byteAfter mem base count (addr + 8 + i) = _
    unfold Splice.byteAfter
    have distinct : addr + 8 + i ≠ base := by simp [addr, RangesRemove.slotAddress]; omega
    rw [if_neg distinct, if_neg (by change ¬ (addr + 8 + i < addr); omega),
      if_neg (by change ¬ (addr + 8 + i < addr + 8); omega),
      if_pos (by change addr + 8 + i < addr + 16; omega)]
    congr 1
    omega
  change (⟨_, _⟩ : Interval) = splice.interval
  rw [lower, upper]

/-- Earlier slots read identically after the selected slot is published. -/
theorem entryAt_splice_prefix (mem : ByteMemory) (base count index : Nat) (splice : Splice)
    (earlier : index < splice.first) :
    entryAt (splice.byteAfter mem base count) (RangesRemove.slotAddress base index) =
      entryAt mem (RangesRemove.slotAddress base index) := by
  have eqByte (d : Nat) (bound : d < 16) :
      splice.byteAfter mem base count (RangesRemove.slotAddress base index + d) =
      mem (RangesRemove.slotAddress base index + d) := by
    unfold Splice.byteAfter RangesRemove.slotAddress
    rw [if_neg (by omega), if_pos (by omega)]
  have eqWord (d : Nat) (bound : d ≤ 8) :
      readWord (splice.byteAfter mem base count) (RangesRemove.slotAddress base index + d) =
      readWord mem (RangesRemove.slotAddress base index + d) := by
    unfold readWord
    have eq : (Vector.ofFn fun i : Fin 8 =>
        splice.byteAfter mem base count (RangesRemove.slotAddress base index + d + i.val)) =
        (Vector.ofFn fun i : Fin 8 => mem (RangesRemove.slotAddress base index + d + i.val)) := by
      ext i hi
      simpa [Nat.add_assoc] using eqByte (d+i) (by omega)
    rw [eq]
  unfold entryAt
  rw [show readWord (splice.byteAfter mem base count) (RangesRemove.slotAddress base index) =
      readWord mem (RangesRemove.slotAddress base index) from eqWord 0 (by decide),
    eqWord 8 (by decide)]

/-- Every active suffix slot reads all sixteen bytes from its original source slot. -/
theorem entryAt_splice_suffix (mem : ByteMemory) (base count index : Nat) (splice : Splice)
    (later : splice.first < index) (activeSlot : index < count + splice.first + 1 - splice.past)
    (ordered : splice.first ≤ splice.past) :
    entryAt (splice.byteAfter mem base count) (RangesRemove.slotAddress base index) =
      entryAt mem (RangesRemove.slotAddress base (index + splice.past - (splice.first + 1))) := by
  let newCount := count + splice.first + 1 - splice.past
  let source := index + splice.past - (splice.first + 1)
  have sourceBound : source < count := by dsimp [source]; omega
  have eqByte (d : Nat) (bound : d < 16) :
      splice.byteAfter mem base count (RangesRemove.slotAddress base index + d) =
      mem (RangesRemove.slotAddress base source + d) := by
    unfold Splice.byteAfter
    dsimp only
    have beyond : RangesRemove.slotAddress base splice.first + 16 ≤
        RangesRemove.slotAddress base index + d := by unfold RangesRemove.slotAddress; omega
    have distinct : RangesRemove.slotAddress base index + d ≠ base := by
      unfold RangesRemove.slotAddress
      omega
    have inside : RangesRemove.slotAddress base index + d <
        RangesRemove.slotAddress base (max count newCount) := by
      have bound := Nat.lt_of_lt_of_le activeSlot (Nat.le_max_right count newCount)
      unfold RangesRemove.slotAddress
      omega
    have offset : RangesRemove.slotAddress base index + d - base - 8 = 16 * index + d := by
      unfold RangesRemove.slotAddress
      omega
    rw [if_neg distinct, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [if_pos inside, offset]
    have slot : (16 * index + d) / 16 = index := by omega
    have byte : (16 * index + d) % 16 = d := by omega
    rw [slot, byte]
    have sourceIndex : (if splice.past = splice.first then index - 1
      else min (index + (splice.past - splice.first - 1)) (count - 1)) = source := by
      split
      · dsimp [source]
        omega
      · rw [Nat.min_eq_left (by dsimp [source] at sourceBound; omega)]
        dsimp [source]
        omega
    rw [sourceIndex]
  have eqWord (d : Nat) (bound : d ≤ 8) :
      readWord (splice.byteAfter mem base count) (RangesRemove.slotAddress base index + d) =
      readWord mem (RangesRemove.slotAddress base source + d) := by
    unfold readWord
    have eq : (Vector.ofFn fun i : Fin 8 =>
        splice.byteAfter mem base count (RangesRemove.slotAddress base index + d + i.val)) =
        (Vector.ofFn fun i : Fin 8 => mem (RangesRemove.slotAddress base source + d + i.val)) := by
      ext i hi
      simpa [Nat.add_assoc] using eqByte (d+i) (by omega)
    rw [eq]
  unfold entryAt
  rw [show readWord (splice.byteAfter mem base count) (RangesRemove.slotAddress base index) =
    readWord mem (RangesRemove.slotAddress base source) from eqWord 0 (by decide), eqWord 8 (by decide)]

/-- The byte representation realizes the splice on the active list, including its count. -/
theorem active_splice (mem : ByteMemory) (base : Nat) (splice : Splice)
    (ordered : splice.first ≤ splice.past) (pastFits : splice.past ≤ RangesRemove.count mem base)
    (headerFits : RangesRemove.count mem base + splice.first + 1 - splice.past < 256) :
    active (splice.byteAfter mem base (RangesRemove.count mem base)) base =
      splice.apply (active mem base) := by
  let count := RangesRemove.count mem base
  let out := splice.byteAfter mem base count
  let newCount := count + splice.first + 1 - splice.past
  have countEq : RangesRemove.count out base = newCount := by
    simp [RangesRemove.count, out, Splice.byteAfter, newCount]
    exact headerFits
  have oldLen : (active mem base).length = count := active_length _ _
  have prefixLen : ((active mem base).take splice.first).length = splice.first := by
    rw [List.length_take, oldLen, Nat.min_eq_left (by omega)]
  have outLen : (active out base).length = newCount := (active_length _ _).trans countEq
  have rightLen : (splice.apply (active mem base)).length = newCount := by
    simp only [Splice.apply, List.length_append, prefixLen, List.length_cons,
      List.length_drop, oldLen]
    dsimp [newCount]
    omega
  have slot (m : ByteMemory) (i : Nat) (h : i < (active m base).length) :
      (active m base)[i] = entryAt m (RangesRemove.slotAddress base i) := by
    simp [active]
  apply List.ext_getElem (outLen.trans rightLen.symm)
  intro i left right
  rw [slot out i left]
  change i < (active out base).length at left
  rw [outLen] at left
  by_cases before : i < splice.first
  · change _ = (((active mem base).take splice.first ++
      [splice.interval] ++ (active mem base).drop splice.past)[i])
    rw [List.getElem_append_left (by simp [prefixLen]; omega),
      List.getElem_append_left (by simpa [prefixLen] using before), List.getElem_take]
    rw [slot mem i (by rw [oldLen]; omega)]
    exact entryAt_splice_prefix mem base count i splice before
  · by_cases selected : i = splice.first
    · subst i
      change _ = (((active mem base).take splice.first ++
        [splice.interval] ++ (active mem base).drop splice.past)[splice.first])
      rw [List.getElem_append_left (by simp [prefixLen]),
        List.getElem_append_right (by rw [prefixLen]; exact Nat.le_refl _)]
      simp only [prefixLen, Nat.sub_self, List.getElem_cons_zero]
      exact entryAt_splice_replacement mem base count splice
    · change _ = (((active mem base).take splice.first ++
        [splice.interval] ++ (active mem base).drop splice.past)[i])
      rw [List.getElem_append_right (by simp [prefixLen]; omega), List.getElem_drop]
      have pos : splice.past + (i - (splice.first + 1)) = i + splice.past - (splice.first + 1) := by omega
      simp only [List.length_append, List.length_cons, List.length_nil, prefixLen, Nat.zero_add]
      rw [slot mem _ (by rw [oldLen]; dsimp [newCount] at left; omega), pos]
      exact entryAt_splice_suffix mem base count i splice (by omega) left ordered

/-- Public input equality determines the status, count, and admitted active output. -/
theorem reference_public (before other : ByteMemory) (base arg : Nat)
    (request : requestAt other arg = requestAt before arg)
    (count : RangesRemove.count before base = RangesRemove.count other base)
    (rows : RangesRemove.supportedCapacity (requestAt before arg).capacity →
      RangesRemove.count before base ≤ (requestAt before arg).capacity →
      active before base = active other base) :
    (reference before base arg).1 = (reference other base arg).1 ∧
      RangesRemove.count (reference before base arg).2 base =
        RangesRemove.count (reference other base arg).2 base ∧
      (RangesRemove.supportedCapacity (requestAt before arg).capacity →
        RangesRemove.count (reference before base arg).2 base ≤ (requestAt before arg).capacity →
        active (reference before base arg).2 base = active (reference other base arg).2 base) := by
  refine ⟨reference_status_public before other base arg request count rows, ?_⟩
  let req := requestAt before arg
  let n := RangesRemove.count before base
  have eqResult (h : (reference before base arg).1 ≠ 0) : (reference other base arg).1 ≠ 0 :=
    (reference_status_public before other base arg request count rows) ▸ h
  have fail (h : (reference before base arg).1 ≠ 0) :
      RangesRemove.count (reference before base arg).2 base =
        RangesRemove.count (reference other base arg).2 base ∧
      (RangesRemove.supportedCapacity req.capacity →
        RangesRemove.count (reference before base arg).2 base ≤ req.capacity →
        active (reference before base arg).2 base = active (reference other base arg).2 base) := by
    rw [reference_rollback before base arg h, reference_rollback other base arg (eqResult h)]
    exact ⟨count, rows⟩
  by_cases cap : RangesRemove.supportedCapacity req.capacity
  · by_cases fit : n ≤ req.capacity
    · have rowsEq := rows cap fit
      have sound := plan_sound (active before base) req
      have eq : plan (active other base) (requestAt other arg) = plan (active before base) req := by
        rw [request, ← rowsEq]
      cases found : plan (active before base) req with
      | mk status splice =>
        rw [found] at eq sound
        rcases splice with _ | splice
        · have statusEq : (reference before base arg).1 = status := by
            change (plan (active before base) req).1 = status
            rw [found]
          apply fail
          rw [statusEq]
          rcases sound with h | h
          · rw [h]; decide
          · rw [h]; decide
        · obtain ⟨_, _, ordered, past, _, capacityBound⟩ := sound
          rw [active_length] at past capacityBound
          have capBound : req.capacity ≤ 6 := by
            change req.capacity = 4 ∨ req.capacity = 6 at cap
            omega
          have headerFits : n + splice.first + 1 - splice.past < 256 := by
            change n + splice.first + 1 - splice.past ≤ req.capacity at capacityBound
            omega
          have left : (reference before base arg).2 = splice.byteAfter before base n := by
            unfold reference
            rw [show requestAt before arg = req from rfl, found]
          have right : (reference other base arg).2 =
              splice.byteAfter other base (RangesRemove.count other base) := by
            unfold reference
            rw [eq]
          have leftRows := active_splice before base splice ordered past headerFits
          change RangesRemove.count before base + splice.first + 1 - splice.past < 256 at headerFits
          rw [count] at past headerFits
          have rightRows := active_splice other base splice ordered past headerFits
          rw [left, right]
          have newRows : active (splice.byteAfter before base n) base =
              active (splice.byteAfter other base (RangesRemove.count other base)) base := by
            change active (splice.byteAfter before base (RangesRemove.count before base)) base = _
            rw [leftRows, rightRows, rowsEq]
          exact ⟨by simpa only [active_length] using congrArg List.length newRows, fun _ _ => newRows⟩
    · apply fail
      have tooMany : req.capacity < n := Nat.lt_of_not_ge fit
      have invalid : (req.capacity ≠ 4 ∧ req.capacity ≠ 6) ∨
          req.capacity < (active before base).length ∨ req.incoming.stop < req.incoming.start := by
        rw [active_length]
        exact .inr (.inl tooMany)
      change (plan (active before base) req).1 ≠ 0
      rw [plan, if_pos invalid]
      decide
  · apply fail
    have invalid : (req.capacity ≠ 4 ∧ req.capacity ≠ 6) ∨
        req.capacity < (active before base).length ∨ req.incoming.stop < req.incoming.start := by
      change ¬ (req.capacity = 4 ∨ req.capacity = 6) at cap
      exact .inl ⟨fun h => cap (.inl h), fun h => cap (.inr h)⟩
    change (plan (active before base) req).1 ≠ 0
    rw [plan, if_pos invalid]
    decide

/-- A disjoint full loss list replaces the suffix from the clamped gap index through the old tail. -/
theorem reference_full_loss_gap (mem : ByteMemory) (base arg : Nat)
    (full : RangesRemove.count mem base = 4)
    (capacity : (requestAt mem arg).capacity = 4)
    (ordered : ¬ (requestAt mem arg).incoming.stop < (requestAt mem arg).incoming.start)
    (front rest : List Interval) (split : active mem base = front ++ rest)
    (earlier : ∀ r ∈ front, r.stop < (requestAt mem arg).incoming.start)
    (gap : ∀ r, rest.head? = some r →
      ¬ r.stop < (requestAt mem arg).incoming.start ∧ (requestAt mem arg).incoming.stop < r.start)
    (last : Interval) (tail : (active mem base).getLast? = some last) :
    reference mem base arg =
      (0, (Splice.mk (min front.length 3) 4 (hull (requestAt mem arg).incoming last)).byteAfter mem base 4) := by
  have count : (active mem base).length = 4 := (active_length mem base).trans full
  have exact : exactSplice (active mem base) (requestAt mem arg).incoming =
      ⟨front.length, front.length, (requestAt mem arg).incoming⟩ := by
    exact (congrArg (fun list => exactSplice list (requestAt mem arg).incoming) split).trans
      (exactSplice_gap front rest _ earlier gap)
  let splice := Splice.mk (min front.length 3) 4 (hull (requestAt mem arg).incoming last)
  have planned : plan (active mem base) (requestAt mem arg) = (0, some splice) := by
    unfold plan
    simp only [count, capacity, ordered, exact, Nat.lt_irrefl,
      show ¬ (4 : Nat) ≠ 4 by decide, and_false, false_and, or_false, if_false, if_true]
    simp only [coverLossGap, tail, count, splice]
  unfold reference
  rw [planned, full]

end Quic.RangesAdd
