import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd

private abbrev Before (a b : Interval) : Prop := a.stop < b.start
private abbrev Valid (a : Interval) : Prop := a.start ≤ a.stop

private theorem hull_valid {a b : Interval} (ha : Valid a) (hb : Valid b) : Valid (hull a b) := by
  unfold Valid hull
  dsimp
  by_cases start : a.start ≤ b.start <;> by_cases stop : a.stop ≤ b.stop
  · simp only [if_pos start, if_pos stop]
    exact Nat.le_trans ha stop
  · simpa [start, stop] using ha
  · simpa [start, stop] using hb
  · simp only [if_neg start, if_neg stop]
    exact Nat.le_trans hb (Nat.le_of_lt (Nat.lt_of_not_ge stop))

private theorem hull_before {a b c : Interval} (ha : Before a c) (hb : Before b c) :
    Before (hull a b) c := by
  unfold Before hull
  dsimp
  split
  · exact hb
  · exact ha

private theorem before_hull {a b c : Interval} (hb : Before a b) (hc : Before a c) :
    Before a (hull b c) := by
  unfold Before hull
  dsimp
  split
  · exact hb
  · exact hc

private theorem fold_valid {xs : List Interval} (seed : Interval)
    (seedValid : Valid seed) (h : ∀ a ∈ xs, Valid a) : Valid (xs.foldl hull seed) := by
  induction xs generalizing seed with
  | nil => exact seedValid
  | cons a xs ih =>
    exact ih (hull seed a) (hull_valid seedValid (h a (by simp))) (fun b hb => h b (by simp [hb]))

private theorem fold_before {xs : List Interval} (seed target : Interval)
    (seedBefore : Before seed target) (h : ∀ a ∈ xs, Before a target) :
    Before (xs.foldl hull seed) target := by
  induction xs generalizing seed with
  | nil => exact seedBefore
  | cons a xs ih =>
    exact ih (hull seed a) (hull_before seedBefore (h a (by simp))) (fun b hb => h b (by simp [hb]))

private theorem before_fold {xs : List Interval} (seed source : Interval)
    (seedAfter : Before source seed) (h : ∀ a ∈ xs, Before source a) :
    Before source (xs.foldl hull seed) := by
  induction xs generalizing seed with
  | nil => exact seedAfter
  | cons a xs ih =>
    exact ih (hull seed a) (before_hull seedAfter (h a (by simp))) (fun b hb => h b (by simp [hb]))

private theorem mem_takeWhile {α : Type} (p : α → Bool) {xs : List α} {a : α}
    (h : a ∈ xs.takeWhile p) : p a = true := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.mp h with eq | rest
      · simpa [eq] using hb
      · exact ih rest
    · simp at h

private theorem take_takeWhile {α : Type} (p : α → Bool) (xs : List α) :
    xs.take (xs.takeWhile p).length = xs.takeWhile p := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h]

private theorem drop_takeWhile {α : Type} (p : α → Bool) (xs : List α) :
    xs.drop (xs.takeWhile p).length = xs.dropWhile p := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h]

private theorem replace_middle (front middle tail : List Interval)
    (incoming : Interval) (input : wellFormed (front ++ middle ++ tail))
    (incomingValid : Valid incoming)
    (frontBefore : ∀ r ∈ front, Before r incoming)
    (tailAfter : ∀ r ∈ tail, Before incoming r) :
    wellFormed (front ++ [middle.foldl hull incoming] ++ tail) := by
  obtain ⟨valid, order⟩ := input
  rw [List.pairwise_append, List.pairwise_append] at order
  obtain ⟨⟨leftOrder, _, leftMiddle⟩, rightOrder, rightAll⟩ := order
  let combined := middle.foldl hull incoming
  have combinedValid : Valid combined :=
    fold_valid incoming incomingValid fun a ha => valid a (by simp [ha])
  have combinedBefore : ∀ r ∈ tail, Before combined r := by
    intro r hr
    exact fold_before incoming r (tailAfter r hr) (fun a ha => rightAll a (by simp [ha]) r hr)
  have beforeCombined : ∀ r ∈ front, Before r combined := by
    intro r hr
    exact before_fold incoming r (frontBefore r hr) (leftMiddle r hr)
  constructor
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | ha) | ha
    · exact valid a (by simp [ha])
    · simpa [ha] using combinedValid
    · exact valid a (by simp [ha])
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨leftOrder, by simp, fun a ha b hb => ?_⟩, rightOrder, ?_⟩
    · have eq := List.mem_singleton.mp hb
      exact eq ▸ beforeCombined a ha
    · intro a ha b hb
      rcases List.mem_append.mp ha with ha | ha
      · exact rightAll a (by simp [ha]) b hb
      · have eq := List.mem_singleton.mp ha
        exact eq ▸ combinedBefore b hb

private theorem ordered_dropWhile (xs : List Interval) (incoming : Interval)
    (valid : ∀ r ∈ xs, Valid r) (order : xs.Pairwise Before) :
    ∀ r ∈ xs.dropWhile (fun a => decide (a.start ≤ incoming.stop)), Before incoming r := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a.start ≤ incoming.stop
    · rw [List.dropWhile_cons_of_pos (by simpa using h)]
      exact ih (fun r hr => valid r (by simp [hr])) (List.pairwise_cons.mp order).2
    · rw [List.dropWhile_cons_of_neg]
      · intro r hr
        have ar : Before incoming a := Nat.lt_of_not_ge h
        rcases List.mem_cons.mp hr with eq | rest
        · exact eq ▸ ar
        · have ab : Before a r := (List.pairwise_cons.mp order).1 r rest
          exact Nat.lt_trans (Nat.lt_of_lt_of_le ar (valid a (by simp))) ab
      · simpa using h

/-- Exact insertion and coalescing preserve increasing, separated ranges. -/
theorem exactSplice_ordered (entries : List Interval) (incoming : Interval)
    (input : wellFormed entries) (range : Valid incoming) :
    wellFormed ((exactSplice entries incoming).apply entries) := by
  let earlier := fun (r : Interval) => decide (r.stop < incoming.start)
  let touching := fun (r : Interval) => decide (r.start ≤ incoming.stop)
  let front := entries.takeWhile earlier
  let pending := entries.dropWhile earlier
  let middle := pending.takeWhile touching
  let tail := pending.dropWhile touching
  have join : front ++ pending = entries := List.takeWhile_append_dropWhile
  have pendingJoin : middle ++ tail = pending := List.takeWhile_append_dropWhile
  have inOrder : wellFormed (front ++ middle ++ tail) := by
    rwa [List.append_assoc, pendingJoin, join]
  have frontBefore : ∀ r ∈ front, Before r incoming := by
    intro r member
    exact of_decide_eq_true (mem_takeWhile earlier member)
  have pendingMembers : ∀ r ∈ pending, r ∈ entries := fun _ hr => List.dropWhile_subset earlier hr
  have pendingOrdered : pending.Pairwise Before := input.2.sublist (List.dropWhile_sublist earlier)
  have tailAfter : ∀ r ∈ tail, Before incoming r :=
    ordered_dropWhile pending incoming (fun r hr => input.1 r (pendingMembers r hr)) pendingOrdered
  have goal := replace_middle front middle tail incoming inOrder range frontBefore tailAfter
  have first : entries.take front.length = front := take_takeWhile earlier entries
  have afterFirst : entries.drop front.length = pending := drop_takeWhile earlier entries
  have afterMiddle : pending.drop middle.length = tail := drop_takeWhile touching pending
  have afterBoth : entries.drop (front.length + middle.length) = tail := by
    rw [← List.drop_drop, afterFirst, afterMiddle]
  change wellFormed (Splice.apply
    ⟨front.length, front.length + ((entries.drop front.length).takeWhile touching).length,
      ((entries.drop front.length).takeWhile touching).foldl hull incoming⟩ entries)
  rw [afterFirst]
  change wellFormed (entries.take front.length ++ [middle.foldl hull incoming] ++
    entries.drop (front.length + middle.length))
  rw [first, afterBoth]
  exact goal

private theorem separate_incoming (entries : List Interval) (incoming : Interval)
    (gap : (exactSplice entries incoming).first = (exactSplice entries incoming).past) :
    (exactSplice entries incoming).interval = incoming := by
  let earlier := entries.takeWhile (fun r => decide (r.stop < incoming.start))
  let joining := (entries.drop earlier.length).takeWhile (fun r => decide (r.start ≤ incoming.stop))
  change earlier.length = earlier.length + joining.length at gap
  have empty : joining = [] := List.length_eq_zero_iff.mp (by omega)
  change joining.foldl hull incoming = incoming
  rw [empty]
  rfl

/-- Widening a full loss-list suffix leaves its prefix strictly separated. -/
theorem lossSplice_ordered (entries : List Interval) (incoming : Interval)
    (input : wellFormed entries) (range : Valid incoming) (nonempty : entries ≠ [])
    (gap : (exactSplice entries incoming).first = (exactSplice entries incoming).past) :
    wellFormed ((coverLossGap entries (exactSplice entries incoming)).apply entries) := by
  let last := entries.getLast nonempty
  let position := min (exactSplice entries incoming).first (entries.length - 1)
  let front := entries.take position
  have lastValid : Valid last := input.1 last (List.getLast_mem nonempty)
  have lastSplit : entries.take (entries.length - 1) ++ [last] = entries :=
    List.take_append_getLast entries nonempty
  have splitOrder : (entries.take (entries.length - 1) ++ [last]).Pairwise Before := by
    rw [lastSplit]
    exact input.2
  have beforeLast : ∀ a ∈ front, Before a last := by
    intro a ha
    have subset := List.take_sublist_take_left (l := entries)
      (Nat.min_le_right (exactSplice entries incoming).first (entries.length - 1))
    exact (List.pairwise_append.mp splitOrder).2.2 a (subset.subset ha) last (by simp)
  have beforeIncoming : ∀ a ∈ front, Before a incoming := by
    intro a ha
    have subset := List.take_sublist_take_left (l := entries)
      (Nat.min_le_left (exactSplice entries incoming).first (entries.length - 1))
    have mem := subset.subset ha
    change a ∈ entries.take (entries.takeWhile (fun r => decide (r.stop < incoming.start))).length at mem
    rw [take_takeWhile] at mem
    exact of_decide_eq_true (mem_takeWhile (fun r : Interval => decide (r.stop < incoming.start)) mem)
  have finalOrder : wellFormed (front ++ [hull incoming last]) := by
    constructor
    · intro a ha
      rcases List.mem_append.mp ha with inFront | inLast
      · exact input.1 a (List.mem_of_mem_take inFront)
      · have eq := List.mem_singleton.mp inLast
        exact eq ▸ hull_valid range lastValid
    · rw [List.pairwise_append]
      refine ⟨input.2.sublist (List.take_sublist _ _), by simp, ?_⟩
      intro a ha b hb
      have eq := List.mem_singleton.mp hb
      exact eq ▸ before_hull (beforeIncoming a ha) (beforeLast a ha)
  unfold coverLossGap
  rw [List.getLast?_eq_some_getLast nonempty]
  simp only [Splice.apply, List.drop_length, List.append_nil, separate_incoming entries incoming gap]
  exact finalOrder

theorem plan_approved_ordered (entries : List Interval) (request : Request) (splice : Splice)
    (input : wellFormed entries) (chosen : (plan entries request).2 = some splice) :
    wellFormed (splice.apply entries) := by
  by_cases invalid : (request.capacity ≠ 4 ∧ request.capacity ≠ 6) ∨
      request.capacity < entries.length ∨ request.incoming.stop < request.incoming.start
  · simp [plan, invalid] at chosen
  · have range : Valid request.incoming :=
      Nat.le_of_not_gt (fun reversed => invalid (Or.inr (Or.inr reversed)))
    have fits : entries.length ≤ request.capacity :=
      Nat.le_of_not_gt (fun tooMany => invalid (Or.inr (Or.inl tooMany)))
    by_cases exactFits :
        (exactSplice entries request.incoming).first < (exactSplice entries request.incoming).past ∨
          entries.length < request.capacity
    · simp only [plan, if_neg invalid, if_pos exactFits, Option.some.injEq] at chosen
      exact chosen ▸ exactSplice_ordered entries request.incoming input range
    · by_cases loss : request.capacity = 4
      · simp only [plan, if_neg invalid, if_neg exactFits, if_pos loss, Option.some.injEq] at chosen
        have full : entries.length = request.capacity := Nat.le_antisymm fits
          (Nat.le_of_not_gt (fun room => exactFits (Or.inr room)))
        have nonempty : entries ≠ [] := by
          intro empty
          simp [empty, loss] at full
        have gap : (exactSplice entries request.incoming).first = (exactSplice entries request.incoming).past :=
          Nat.le_antisymm (exactSplice_bounds entries request.incoming).1
            (Nat.le_of_not_gt fun touch => exactFits (Or.inl touch))
        exact chosen ▸ lossSplice_ordered entries request.incoming input range nonempty gap
      · simp only [plan, if_neg invalid, if_neg exactFits, if_neg loss] at chosen
        contradiction

/-- The reference splice supplies the same three scan regions used by the machine. -/
theorem exactSplice_window (entries : List Interval) (incoming : Interval)
    (input : wellFormed entries) :
    ∃ front middle tail,
      entries = front ++ middle ++ tail ∧
      exactSplice entries incoming = ⟨front.length, front.length + middle.length, middle.foldl hull incoming⟩ ∧
      (∀ r ∈ front, r.stop < incoming.start) ∧
      (∀ r ∈ middle, r.start ≤ incoming.stop) ∧
      (∀ r, (middle ++ tail).head? = some r → incoming.start ≤ r.stop) ∧
      (∀ r ∈ tail, (middle.foldl hull incoming).stop < r.start) := by
  let earlier := fun (r : Interval) => decide (r.stop < incoming.start)
  let touching := fun (r : Interval) => decide (r.start ≤ incoming.stop)
  let front := entries.takeWhile earlier
  let pending := entries.dropWhile earlier
  let middle := pending.takeWhile touching
  let tail := pending.dropWhile touching
  have join : front ++ pending = entries := List.takeWhile_append_dropWhile
  have pendingJoin : middle ++ tail = pending := List.takeWhile_append_dropWhile
  have reconstruct : entries = front ++ middle ++ tail := by rw [List.append_assoc, pendingJoin, join]
  have pendingMembers : ∀ r ∈ pending, r ∈ entries := fun _ hr => List.dropWhile_subset earlier hr
  have compareRest : ∀ r ∈ tail, incoming.stop < r.start :=
    ordered_dropWhile pending incoming (fun r hr => input.1 r (pendingMembers r hr))
      (input.2.sublist (List.dropWhile_sublist earlier))
  have tailBeyond r (hr : r ∈ tail) : ∀ q ∈ middle, q.stop < r.start := by
    have pair := input.2
    rw [reconstruct, List.pairwise_append, List.pairwise_append] at pair
    intro q hq
    exact pair.2.2 q (List.mem_append_right front hq) r hr
  have foldStillBefore (rows : List Interval) (current r : Interval)
      (before : current.stop < r.start) (others : ∀ q ∈ rows, q.stop < r.start) :
      (rows.foldl hull current).stop < r.start := by
    induction rows generalizing current with
    | nil => exact before
    | cons q qs ih =>
      apply ih
      · change (if current.stop ≤ q.stop then q.stop else current.stop) < r.start
        split
        · exact others q (by simp)
        · exact before
      · intro a ha
        exact others a (List.mem_cons_of_mem q ha)
  have headPending (rows : List Interval) (r : Interval) (atHead : (rows.dropWhile earlier).head? = some r) :
      incoming.start ≤ r.stop := by
    induction rows with
    | nil => simp at atHead
    | cons q qs ih =>
      by_cases e : q.stop < incoming.start
      · apply ih
        simpa [earlier, e] using atHead
      · have same : q = r := by simpa [earlier, e] using atHead
        subst r
        exact Nat.le_of_not_gt e
  refine ⟨front,middle,tail,reconstruct,?_,?_,?_,?_,fun r hr =>
    foldStillBefore middle incoming r (compareRest r hr) (tailBeyond r hr)⟩
  · change Splice.mk front.length (front.length + ((entries.drop front.length).takeWhile touching).length)
      (((entries.drop front.length).takeWhile touching).foldl hull incoming) = _
    rw [show entries.drop front.length = pending from drop_takeWhile earlier entries]
  · intro r hr
    exact of_decide_eq_true (mem_takeWhile earlier hr)
  · intro r hr
    exact of_decide_eq_true (mem_takeWhile touching hr)
  · intro r hr
    rw [pendingJoin] at hr
    exact headPending entries r hr

/-- Once the first sorted interval is folded, later intervals can only change the upper endpoint. -/
theorem fold_hull_start_of_first (incoming first : Interval) (rest : List Interval)
    (valid : first.start ≤ first.stop)
    (ordered : ∀ r ∈ rest, first.stop < r.start) :
    (rest.foldl hull (hull incoming first)).start =
      (if first.start < incoming.start then first.start else incoming.start) := by
  have foldFixed (items : List Interval) (acc : Interval)
      (starts : ∀ r ∈ items, acc.start ≤ r.start) :
      (items.foldl hull acc).start = acc.start := by
    induction items generalizing acc with
    | nil => rfl
    | cons r tail ih =>
      have head := starts r (by simp)
      have eq : (hull acc r).start = acc.start := by simp [hull, head]
      rw [List.foldl_cons, ih (hull acc r), eq]
      intro item h
      rw [eq]
      exact starts item (by simp [h])
  have lower : (hull incoming first).start ≤ first.start := by
    simp only [hull]
    split
    · assumption
    · exact Nat.le_refl _
  rw [foldFixed rest (hull incoming first)]
  · simp only [hull]
    by_cases h : first.start < incoming.start
    · have opposite : ¬ incoming.start ≤ first.start := Nat.not_le_of_lt h
      rw [if_pos h, if_neg opposite]
    · have opposite : incoming.start ≤ first.start := Nat.le_of_not_gt h
      rw [if_neg h, if_pos opposite]
  · intro r hr
    exact Nat.le_trans lower (Nat.le_trans valid (Nat.le_of_lt (ordered r hr)))

/-- The upper endpoint fold projects to the strict upper-bound selection used by the leaf. -/
theorem fold_hull_stop (incoming : Interval) (items : List Interval) :
    (items.foldl hull incoming).stop =
      (items.map (fun r => r.stop)).foldl (fun a b => if a < b then b else a) incoming.stop := by
  induction items generalizing incoming with
  | nil => rfl
  | cons r tail ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih]
    have same : (hull incoming r).stop =
        (if incoming.stop < r.stop then r.stop else incoming.stop) := by
      simp only [hull]
      by_cases h : incoming.stop < r.stop
      · have le : incoming.stop ≤ r.stop := Nat.le_of_lt h
        rw [if_pos le, if_pos h]
      · rw [if_neg h]
        split
        · rename_i le
          apply BitVec.eq_of_toNat_eq
          change incoming.stop.toNat ≤ r.stop.toNat at le
          change ¬ incoming.stop.toNat < r.stop.toNat at h
          omega
        · rfl
    rw [same]

attribute [local irreducible] plan


/-- Successful reference mutations respect the capacity and the coalesced ordering invariant. -/
theorem reference_valid_output (mem : ByteMemory) (base arg : Nat)
    (inputOrder : RangesRemove.supportedCapacity (requestAt mem arg).capacity →
      RangesRemove.count mem base ≤ (requestAt mem arg).capacity → wellFormed (active mem base))
    (success : (reference mem base arg).1 = 0) :
    RangesRemove.count (reference mem base arg).2 base ≤ (requestAt mem arg).capacity ∧
      wellFormed (active (reference mem base arg).2 base) := by
  let req := requestAt mem arg
  let rows := active mem base
  let n := RangesRemove.count mem base
  have rowCount : rows.length = n := active_length _ _
  have sound := plan_sound rows req
  have cap : RangesRemove.supportedCapacity req.capacity := by
    apply Classical.byContradiction
    intro missing
    change ¬ (req.capacity = 4 ∨ req.capacity = 6) at missing
    have unsupported : req.capacity ≠ 4 ∧ req.capacity ≠ 6 :=
      ⟨fun h => missing (.inl h), fun h => missing (.inr h)⟩
    change (plan rows req).1 = 0 at success
    have bad : (req.capacity ≠ 4 ∧ req.capacity ≠ 6) ∨
        req.capacity < rows.length ∨ req.incoming.stop < req.incoming.start := .inl unsupported
    rw [plan, if_pos bad] at success
    exact (by decide : (2 : UInt64) ≠ 0) success
  have capBound : req.capacity ≤ 6 := by
    change req.capacity = 4 ∨ req.capacity = 6 at cap
    omega
  change (plan rows req).1 = 0 at success
  change RangesRemove.count (match (plan rows req).2 with
    | none => mem
    | some splice => splice.byteAfter mem base n) base ≤ req.capacity ∧
    wellFormed (active (match (plan rows req).2 with
    | none => mem
    | some splice => splice.byteAfter mem base n) base)
  cases eq : plan rows req with
  | mk status splice =>
    rw [eq] at sound success
    rcases splice with _ | splice
    · change status = 1 ∨ status = 2 at sound
      change status = 0 at success
      rcases sound with h | h
      · exact False.elim ((by decide : (1 : UInt64) ≠ 0) (h.symm.trans success))
      · exact False.elim ((by decide : (2 : UInt64) ≠ 0) (h.symm.trans success))
    · obtain ⟨_, fits, ordered, past, _, countBound⟩ := sound
      rw [rowCount] at fits past countBound
      have byteFits : n + splice.first + 1 - splice.past < 256 := by omega
      have activeEq := active_splice mem base splice ordered past byteFits
      change _ ∧ wellFormed (active (splice.byteAfter mem base n) base)
      rw [activeEq]
      constructor
      · change RangesRemove.count (splice.byteAfter mem base n) base ≤ req.capacity
        have countEq : RangesRemove.count (splice.byteAfter mem base n) base =
            n + splice.first + 1 - splice.past := by
          simp [RangesRemove.count, Splice.byteAfter, byteFits]
        rwa [countEq]
      · exact plan_approved_ordered rows req splice (inputOrder cap fits) (congrArg Prod.snd eq)

end Quic.RangesAdd
