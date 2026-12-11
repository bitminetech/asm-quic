import Requirements.QuicDetectLoss

namespace Quic.DetectLoss

private def maxAck (history : List HistoryEntry) (endTime seed : Nat) : Nat :=
  history.foldl (fun acc p =>
    if p.acknowledged && decide (p.timeSent < endTime) then max acc p.timeSent else acc) seed

/-- The greatest acknowledged send time strictly preceding the endpoint.
Zero is a harmless default since every send time is nonnegative. -/
def precedingAck (history : List HistoryEntry) (endTime : Nat) : Nat :=
  maxAck history endTime 0

private theorem upperBound (history : List HistoryEntry) (endTime seed bound : Nat) :
    maxAck history endTime seed ≤ bound ↔
      seed ≤ bound ∧ ∀ p ∈ history, p.acknowledged = true → p.timeSent < endTime →
        p.timeSent ≤ bound := by
  induction history generalizing seed with
  | nil => simp [maxAck]
  | cons head tail ih =>
    simp only [maxAck, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases ack : head.acknowledged = true <;> by_cases h : head.timeSent < endTime
      <;> simp [ack, h, Nat.max_le] <;> grind

/-- The strict interior condition is equivalent to comparing the low endpoint
with the last acknowledged timestamp before the high endpoint. -/
theorem noInteriorAck_iff (history : List HistoryEntry) (low high : Nat) :
    hasInteriorAck history low high = false ↔ precedingAck history high ≤ low := by
  change hasInteriorAck history low high = false ↔ maxAck history high 0 ≤ low
  rw [upperBound]
  simp only [Nat.zero_le, true_and, hasInteriorAck, List.any_eq_false, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h p member ack before
    exact Nat.le_of_not_gt (fun after => h p member ⟨ack, after, before⟩)
  · intro h p member inside
    have bound := h p member inside.1 inside.2.2
    omega

/-- A crossed barrier can retain the preceding endpoint exactly when their
timestamps tie. Otherwise the current endpoint starts the next span. -/
theorem earliestAfterCrossing (previous barrier current : Nat) (old : List Nat)
    (previousVisited : previous ∈ old)
    (oldBounded : ∀ t ∈ old, t ≤ previous)
    (crossed : previous ≤ barrier) (before : barrier < current) :
    let first := if previous = barrier then previous else current
    first ∈ old ++ [current] ∧ barrier ≤ first ∧
      ∀ t ∈ old ++ [current], barrier ≤ t → first ≤ t := by
  simp only [List.mem_append, List.mem_singleton]
  by_cases tied : previous = barrier
  · simp only [if_pos tied]
    refine ⟨Or.inl previousVisited, by omega, ?_⟩
    intro t _ ht
    omega
  · simp only [if_neg tied]
    refine ⟨Or.inr trivial, by omega, ?_⟩
    intro t member ht
    rcases member with oldMember | rfl
    · have bound := oldBounded t oldMember
      omega
    · omega

/-- When the barrier is unchanged, the previous minimum remains eligible after
adding the next chronologically ordered endpoint. -/
theorem earliestWithoutCrossing (first previous barrier current : Nat) (old : List Nat)
    (firstVisited : first ∈ old)
    (oldBounded : ∀ t ∈ old, t ≤ previous)
    (firstEligible : barrier ≤ first)
    (firstLeast : ∀ t ∈ old, barrier ≤ t → first ≤ t)
    (ordered : previous ≤ current) :
    first ∈ old ++ [current] ∧ barrier ≤ first ∧
      ∀ t ∈ old ++ [current], barrier ≤ t → first ≤ t := by
  refine ⟨List.mem_append_left _ firstVisited, firstEligible, ?_⟩
  intro t member ht
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with oldMember | rfl
  · exact firstLeast t oldMember ht
  · exact Nat.le_trans (oldBounded first firstVisited) ordered

/-- The least eligible endpoint gives the greatest valid span ending at the
current endpoint, including the zero-length case with identical timestamps. -/
theorem greatestEndingSpan (history : List HistoryEntry) (current first : Nat)
    (visited : List Nat) (member : first ∈ visited)
    (eligible : precedingAck history current ≤ first)
    (least : ∀ t ∈ visited, precedingAck history current ≤ t → first ≤ t) :
    (∃ t ∈ visited, hasInteriorAck history t current = false ∧
      current - t = current - first) ∧
    ∀ t ∈ visited, hasInteriorAck history t current = false →
      current - t ≤ current - first := by
  refine ⟨⟨first, member, (noInteriorAck_iff _ _ _).2 eligible, rfl⟩, ?_⟩
  intro t mem noAck
  exact Nat.sub_le_sub_left (least t mem ((noInteriorAck_iff _ _ _).1 noAck)) current

private theorem precedingAck_le_iff (history : List HistoryEntry) (endTime bound : Nat) :
    precedingAck history endTime ≤ bound ↔
      ∀ p ∈ history, p.acknowledged = true → p.timeSent < endTime → p.timeSent ≤ bound := by
  simpa [precedingAck] using upperBound history endTime 0 bound

theorem barrierTransition (history : List HistoryEntry) (previous current : Nat)
    (ordered : previous ≤ current) (positive : 0 < current) :
    precedingAck history current = precedingAck history previous ∨
    previous ≤ precedingAck history current ∧ precedingAck history current < current := by
  have monotone : precedingAck history previous ≤ precedingAck history current := by
    apply (precedingAck_le_iff _ _ _).2
    intro p mem ack before
    exact (precedingAck_le_iff _ _ _).1 (Nat.le_refl _) p mem ack
      (Nat.lt_of_lt_of_le before ordered)
  by_cases same : precedingAck history current = precedingAck history previous
  · exact Or.inl same
  · right
    constructor
    · apply Nat.le_of_not_gt
      intro tooSmall
      apply same
      refine Nat.le_antisymm ((precedingAck_le_iff _ _ _).2 ?_) monotone
      intro p mem ack before
      have h : p.timeSent ≤ precedingAck history current :=
        (precedingAck_le_iff _ _ _).1 (Nat.le_refl _) p mem ack before
      exact (precedingAck_le_iff _ _ _).1 (Nat.le_refl _) p mem ack
        (Nat.lt_of_le_of_lt h tooSmall)
    · have h : precedingAck history current ≤ current - 1 :=
        (precedingAck_le_iff _ _ _).2 (by intro p _ _ h; omega)
      omega

/-- Once an acknowledged send time is crossed it is at least the previous
endpoint's timestamp. The retained earliest endpoint is selected by the same
three cases as the detector's sweep. -/
theorem sweepStep (history : List HistoryEntry) (first previous current : Nat)
    (old : List Nat) (firstVisited : first ∈ old) (previousVisited : previous ∈ old)
    (oldBounded : ∀ t ∈ old, t ≤ previous)
    (ordered : previous ≤ current)
    (firstEligible : precedingAck history previous ≤ first)
    (firstLeast : ∀ t ∈ old, precedingAck history previous ≤ t → first ≤ t)
    (positive : 0 < current) :
    let barrier := precedingAck history current
    let next := if barrier = precedingAck history previous then first
      else if previous = barrier then previous else current
    (next ∈ old ++ [current] ∧ barrier ≤ next ∧
      ∀ t ∈ old ++ [current], barrier ≤ t → next ≤ t) ∧
    (∃ t ∈ old ++ [current], hasInteriorAck history t current = false ∧
      current - t = current - next) ∧
    ∀ t ∈ old ++ [current], hasInteriorAck history t current = false →
      current - t ≤ current - next := by
  let barrier := precedingAck history current
  have barrierCase := barrierTransition history previous current ordered positive
  by_cases same : barrier = precedingAck history previous
  · simp only [← show barrier = precedingAck history current from rfl, if_pos same]
    have h := earliestWithoutCrossing first previous barrier current old firstVisited oldBounded
      (same.symm ▸ firstEligible) (fun t ht h => firstLeast t ht (same ▸ h)) ordered
    exact ⟨h, greatestEndingSpan history current first _ h.1 h.2.1 h.2.2⟩
  · simp only [← show barrier = precedingAck history current from rfl, if_neg same]
    have h := earliestAfterCrossing previous barrier current old previousVisited oldBounded
      ((barrierCase.resolve_left same).1) ((barrierCase.resolve_left same).2)
    exact ⟨h, greatestEndingSpan history current _ _ h.1 h.2.1 h.2.2⟩

/-- A maximum over completed endpoint pairs can be advanced by one endpoint.
Pairs with the new endpoint as their early endpoint have zero span. -/
theorem sweepMaximumStep (history : List HistoryEntry) (old : List Nat)
    (previous current best newSpan : Nat)
    (ordered : previous ≤ current)
    (oldBounded : ∀ t ∈ old, t ≤ previous)
    (oldUpper : ∀ a ∈ old, ∀ b ∈ old, hasInteriorAck history a b = false → b - a ≤ best)
    (oldExact : best = 0 ∨ ∃ a ∈ old, ∃ b ∈ old,
      hasInteriorAck history a b = false ∧ b - a = best)
    (newUpper : ∀ a ∈ old ++ [current],
      hasInteriorAck history a current = false → current - a ≤ newSpan)
    (newExact : ∃ a ∈ old ++ [current],
      hasInteriorAck history a current = false ∧ current - a = newSpan) :
    (∀ a ∈ old ++ [current], ∀ b ∈ old ++ [current],
      hasInteriorAck history a b = false → b - a ≤ max best newSpan) ∧
    (max best newSpan = 0 ∨ ∃ a ∈ old ++ [current], ∃ b ∈ old ++ [current],
      hasInteriorAck history a b = false ∧ b - a = max best newSpan) := by
  constructor
  · intro a aMem b bMem noAck
    simp only [List.mem_append, List.mem_singleton] at aMem bMem
    rcases bMem with bOld | rfl
    · rcases aMem with aOld | rfl
      · exact Nat.le_trans (oldUpper a aOld b bOld noAck) (Nat.le_max_left _ _)
      · have h := Nat.le_trans (oldBounded b bOld) ordered
        omega
    · rcases aMem with aOld | rfl
      · exact Nat.le_trans (newUpper a (List.mem_append_left _ aOld) noAck) (Nat.le_max_right _ _)
      · omega
  · by_cases h : best ≤ newSpan
    · rw [Nat.max_eq_right h]
      obtain ⟨a, ha, noAck, eq⟩ := newExact
      exact Or.inr ⟨a, ha, current, by simp, noAck, eq⟩
    · rw [Nat.max_eq_left (by omega)]
      rcases oldExact with zero | ⟨a, ha, b, hb, noAck, eq⟩
      · exact Or.inl zero
      · exact Or.inr ⟨a, List.mem_append_left _ ha, b, List.mem_append_left _ hb, noAck, eq⟩

/-- The batch reference evaluates the maximum over all eligible ordered
endpoint pairs. A bounded maximum with an exact witness equals that fold. -/
private theorem maxFold_le_iff {α : Type} (score : α → Nat) (xs : List α) (seed upper : Nat) :
    xs.foldl (fun acc x => max acc (score x)) seed ≤ upper ↔
    seed ≤ upper ∧ ∀ x ∈ xs, score x ≤ upper := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons]
    constructor
    · rintro ⟨⟨hseed, hx⟩, hxs⟩
      exact ⟨hseed, fun y hy => hy.elim (fun eq => eq.symm ▸ hx) (hxs y)⟩
    · rintro ⟨hseed, h⟩
      exact ⟨⟨hseed, h x (Or.inl rfl)⟩, fun y hy => h y (Or.inr hy)⟩

private def pairScore (history : List HistoryEntry) (high low : Packet) : Nat :=
  if hasInteriorAck history low.timeSent high.timeSent then 0 else high.timeSent - low.timeSent

private theorem pairFold_le_iff (history : List HistoryEntry) (endpoints outer : List Packet)
    (seed upper : Nat) :
    outer.foldl (fun batch high =>
      endpoints.foldl (fun best low =>
        if hasInteriorAck history low.timeSent high.timeSent then best
        else max best (high.timeSent - low.timeSent)) batch) seed ≤ upper ↔
    seed ≤ upper ∧ ∀ high ∈ outer, ∀ low ∈ endpoints, pairScore history high low ≤ upper := by
  have inner (high : Packet) (batch : Nat) :
      endpoints.foldl (fun best low =>
        if hasInteriorAck history low.timeSent high.timeSent then best
        else max best (high.timeSent - low.timeSent)) batch =
      endpoints.foldl (fun best low => max best (pairScore history high low)) batch := by
    congr 1
    funext best low
    unfold pairScore
    split <;> simp
  induction outer generalizing seed with
  | nil => simp
  | cons high tail ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    rw [inner, maxFold_le_iff]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨hseed, hhigh⟩, htail⟩
      exact ⟨hseed, fun p hp => hp.elim (fun eq => eq.symm ▸ hhigh) (htail p)⟩
    · rintro ⟨hseed, h⟩
      exact ⟨⟨hseed, h high (Or.inl rfl)⟩, fun p hp => h p (Or.inr hp)⟩

theorem persistentSpanOfMaximum (firstRTT : Nat) (history : List HistoryEntry)
    (lost : List Packet) (best : Nat)
    (points : List Nat)
    (hpoints : points = (lost.filter fun p => p.ackEliciting &&
      decide (firstRTT < p.timeSent)).map Packet.timeSent)
    (upper : ∀ low ∈ points, ∀ high ∈ points,
      hasInteriorAck history low high = false → high - low ≤ best)
    (exactSpan : best = 0 ∨ ∃ low ∈ points, ∃ high ∈ points,
      hasInteriorAck history low high = false ∧ high - low = best) :
    persistentCongestionSpan (some firstRTT) history lost = best := by
  let endpoints := lost.filter fun p => p.ackEliciting && decide (firstRTT < p.timeSent)
  have bounds (n : Nat) : persistentCongestionSpan (some firstRTT) history lost ≤ n ↔
      ∀ high ∈ endpoints, ∀ low ∈ endpoints, pairScore history high low ≤ n := by
    unfold persistentCongestionSpan
    exact (pairFold_le_iff history endpoints endpoints 0 n).trans (by simp)
  apply Nat.le_antisymm
  · apply (bounds best).2
    intro high hhigh low hlow
    unfold pairScore
    cases h : hasInteriorAck history low.timeSent high.timeSent
    · simp only [Bool.false_eq_true, if_false]
      exact upper _ (hpoints.symm ▸ List.mem_map_of_mem hlow)
        _ (hpoints.symm ▸ List.mem_map_of_mem hhigh) h
    · simp
  · rcases exactSpan with rfl | ⟨low, hlow, high, hhigh, noAck, equal⟩
    · exact Nat.zero_le _
    · rw [hpoints, List.mem_map] at hlow hhigh
      obtain ⟨lp, lmem, rfl⟩ := hlow
      obtain ⟨hp, hmem, rfl⟩ := hhigh
      have h := (bounds _).1 (Nat.le_refl _) hp hmem lp lmem
      simpa [pairScore, noAck, equal] using h

structure SpanSweep where
  earliest : Nat
  last : Nat
  best : Nat

/-- Sweep the eligible send times in order and keep the earliest endpoint
following the latest acknowledged timestamp. -/
def spanStep (history : List HistoryEntry) (state : Option SpanSweep) (current : Nat) :
    Option SpanSweep :=
  match state with
  | none => some ⟨current, current, 0⟩
  | some previous =>
    let barrier := precedingAck history current
    let earliest := if barrier = precedingAck history previous.last then previous.earliest
      else if previous.last = barrier then previous.last else current
    some ⟨earliest, current, max previous.best (current - earliest)⟩

private def spanBest (state : Option SpanSweep) : Nat :=
  match state with
  | none => 0
  | some s => s.best

private structure SweepInvariant (history : List HistoryEntry) (visited : List Nat)
    (s : SpanSweep) : Prop where
  earliestVisited : s.earliest ∈ visited
  lastVisited : s.last ∈ visited
  ordered : ∀ t ∈ visited, t ≤ s.last
  earliestEligible : precedingAck history s.last ≤ s.earliest
  earliestLeast : ∀ t ∈ visited, precedingAck history s.last ≤ t → s.earliest ≤ t
  upper : ∀ a ∈ visited, ∀ b ∈ visited, hasInteriorAck history a b = false → b - a ≤ s.best
  exactSpan : s.best = 0 ∨ ∃ a ∈ visited, ∃ b ∈ visited,
    hasInteriorAck history a b = false ∧ b - a = s.best

private def ValidSweep (history : List HistoryEntry) (visited : List Nat)
    (state : Option SpanSweep) : Prop :=
  match state with
  | none => visited = []
  | some s => SweepInvariant history visited s

private theorem initialSweep (history : List HistoryEntry) (cur : Nat) :
    SweepInvariant history [cur] ⟨cur, cur, 0⟩ := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, Or.inl rfl⟩
  · simp
  · exact (precedingAck_le_iff _ _ _).2 (fun _ _ _ before => Nat.le_of_lt before)
  · simp
  · simp

private theorem advanceSweep (history : List HistoryEntry) (visited : List Nat)
    (state : Option SpanSweep) (current : Nat)
    (prev : ValidSweep history visited state)
    (ordered : ∀ t ∈ visited, t ≤ current) (positive : 0 < current) :
    ValidSweep history (visited ++ [current]) (spanStep history state current) := by
  cases state with
  | none =>
    have empty : visited = [] := prev
    subst visited
    exact initialSweep history current
  | some previous =>
    have inv : SweepInvariant history visited previous := prev
    have order := ordered _ inv.lastVisited
    have cut := sweepStep history previous.earliest previous.last current visited
      inv.earliestVisited inv.lastVisited inv.ordered order inv.earliestEligible
      inv.earliestLeast positive
    have max := sweepMaximumStep history visited previous.last current previous.best _
      order inv.ordered inv.upper inv.exactSpan cut.2.2 cut.2.1
    refine ⟨cut.1.1, by simp, ?_, cut.1.2.1, cut.1.2.2, max.1, max.2⟩
    intro t mem
    simp only [List.mem_append, List.mem_singleton] at mem
    exact mem.elim (ordered t) (fun eq => eq ▸ Nat.le_refl current)

private theorem snocInduction {α : Type} {P : List α → Prop}
    (empty : P []) (snoc : ∀ xs x, P xs → P (xs ++ [x])) (xs : List α) : P xs := by
  have reversed (ys : List α) : P ys.reverse := by
    induction ys with
    | nil => exact empty
    | cons head tail ih => rw [List.reverse_cons]; exact snoc tail.reverse head ih
  simpa only [List.reverse_reverse] using reversed xs.reverse

private theorem foldInvariant (history : List HistoryEntry) (points : List Nat)
    (chronological : points.Pairwise (· ≤ ·))
    (positive : ∀ t ∈ points, 0 < t) :
    ValidSweep history points (points.foldl (spanStep history) none) := by
  induction points using snocInduction with
  | empty => rfl
  | snoc old current ih =>
    have part := List.pairwise_append.mp chronological
    have oldPositive (t : Nat) (mem : t ∈ old) : 0 < t :=
      positive t (List.mem_append_left _ mem)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact advanceSweep history old _ current (ih part.1 oldPositive)
      (fun t mem => part.2.2 t mem current (by simp))
      (positive current (by simp))

/-- The chronological sweep equals the sealed pairwise RFC reference. History
scanning must supply the greatest acknowledged timestamp strictly before
each endpoint, which is exactly the value used in this fold. -/
theorem spanSweep_correct (firstRTT : Nat) (history : List HistoryEntry)
    (lost : List Packet)
    (chronological : lost.Pairwise (fun a b => a.timeSent ≤ b.timeSent)) :
    let points := (lost.filter fun p => p.ackEliciting &&
      decide (firstRTT < p.timeSent)).map Packet.timeSent
    spanBest (points.foldl (spanStep history) none) =
      persistentCongestionSpan (some firstRTT) history lost := by
  let qualifies := fun p : Packet => p.ackEliciting && decide (firstRTT < p.timeSent)
  let points := (lost.filter qualifies).map Packet.timeSent
  have order : points.Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (chronological.filter qualifies)
  have positive (t : Nat) (mem : t ∈ points) : 0 < t := by
    obtain ⟨p, member, rfl⟩ := List.mem_map.1 mem
    have hp : (p.ackEliciting && decide (firstRTT < p.timeSent)) = true :=
      (List.mem_filter.1 member).2
    have ht : firstRTT < p.timeSent := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2
    omega
  have inv := foldInvariant history points order positive
  change spanBest (points.foldl (spanStep history) none) = _
  cases result : points.foldl (spanStep history) none with
  | none =>
    rw [result] at inv
    have empty : points = [] := inv
    symm
    apply persistentSpanOfMaximum firstRTT history lost 0 points rfl
    · simp [empty]
    · exact Or.inl rfl
  | some s =>
    rw [result] at inv
    have valid : SweepInvariant history points s := inv
    exact (persistentSpanOfMaximum firstRTT history lost s.best points rfl
      valid.upper valid.exactSpan).symm

def scanNewestAck (batch : List HistoryEntry) (seed : Nat) : Nat :=
  batch.foldl (fun last p => if p.acknowledged then p.timeSent else last) seed

private theorem scanEqualsMax (batch : List HistoryEntry) (cutoff seed : Nat)
    (ordered : batch.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (before : ∀ p ∈ batch, p.timeSent < cutoff)
    (after : ∀ p ∈ batch, seed ≤ p.timeSent) :
    scanNewestAck batch seed = maxAck batch cutoff seed := by
  induction batch generalizing seed with
  | nil => rfl
  | cons head tail ih =>
    have decomp := List.pairwise_cons.1 ordered
    have allBefore : ∀ p ∈ tail, p.timeSent < cutoff := fun p hp =>
      before p (List.mem_cons_of_mem _ hp)
    have allAfter : ∀ p ∈ tail, seed ≤ p.timeSent := fun p hp =>
      after p (List.mem_cons_of_mem _ hp)
    have hd : head.timeSent < cutoff := before head (by simp)
    have lower : seed ≤ head.timeSent := after head (by simp)
    cases ack : head.acknowledged
    · simp only [scanNewestAck, List.foldl_cons, maxAck, ack, Bool.false_eq_true, Bool.false_and, if_false]
      exact ih seed decomp.2 allBefore allAfter
    · simp only [scanNewestAck, List.foldl_cons, maxAck, ack, if_true, Bool.true_and, decide_eq_true_eq,
        hd, Nat.max_eq_right lower]
      exact ih head.timeSent decomp.2 allBefore decomp.1

private theorem maxAckStays (history : List HistoryEntry) (cutoff seed : Nat)
    (unvisited : ∀ p ∈ history, cutoff ≤ p.timeSent) :
    maxAck history cutoff seed = seed := by
  induction history with
  | nil => rfl
  | cons p tail ih =>
    have notBefore := Nat.not_lt_of_ge (unvisited p (by simp))
    simp only [maxAck, List.foldl_cons, notBefore, decide_false, Bool.and_false, Bool.false_eq_true,
      if_false]
    exact ih (fun h mem => unvisited h (List.mem_cons_of_mem _ mem))

theorem scanNewestAckMember (batch : List HistoryEntry) (seed : Nat) :
    scanNewestAck batch seed = seed ∨
      ∃ p ∈ batch, p.acknowledged = true ∧ scanNewestAck batch seed = p.timeSent := by
  induction batch generalizing seed with
  | nil => left; rfl
  | cons head tail ih =>
    cases ack : head.acknowledged
    · simp only [scanNewestAck, List.foldl_cons, ack, Bool.false_eq_true, if_false]
      rcases ih seed with unchanged | ⟨p, mem, yes, latest⟩
      · exact Or.inl unchanged
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ mem, yes, latest⟩
    · simp only [scanNewestAck, List.foldl_cons, ack, if_true]
      rcases ih head.timeSent with unchanged | ⟨p, mem, yes, latest⟩
      · exact Or.inr ⟨head, by simp, ack, unchanged⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ mem, yes, latest⟩

private theorem maxAckSeed (history : List HistoryEntry) (cutoff a b : Nat) :
    maxAck history cutoff (max a b) = max a (maxAck history cutoff b) := by
  induction history generalizing b with
  | nil => simp [maxAck]
  | cons p tail ih =>
    simp only [maxAck, List.foldl_cons] at ih ⊢
    split <;> simp only [Nat.max_assoc, ih]

/-- Advancing the history cursor across the half-open interval between two
endpoints produces the precise barrier used by the chronological span step.
A zero result denotes an unchanged barrier because all newly crossed times
are positive after the first eligible endpoint. -/
theorem crossedAckBarrier (past batch future : List HistoryEntry) (previous current : Nat)
    (ordered : previous ≤ current)
    (positive : 0 < previous)
    (batchChronological : batch.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (pastTimes : ∀ p ∈ past, p.timeSent < previous)
    (batchTimes : ∀ p ∈ batch, previous ≤ p.timeSent ∧ p.timeSent < current)
    (futureTimes : ∀ p ∈ future, current ≤ p.timeSent) :
    let history := past ++ batch ++ future
    let newlyCrossed := scanNewestAck batch 0
    (newlyCrossed = 0 ↔ precedingAck history current = precedingAck history previous) ∧
    (newlyCrossed ≠ 0 → precedingAck history current = newlyCrossed) := by
  let history := past ++ batch ++ future
  let crossed := scanNewestAck batch 0
  let old := precedingAck past previous
  have oldBound : old < previous := by
    have bound : old ≤ previous - 1 :=
      (precedingAck_le_iff _ _ _).2 (by intro _ _ _ h; omega)
    omega
  have samePast : precedingAck past current = old := by
    apply Nat.le_antisymm
    · apply (precedingAck_le_iff _ _ _).2
      intro p member ack _
      exact (precedingAck_le_iff _ _ _).1 (Nat.le_refl _) p member ack (pastTimes p member)
    · apply (precedingAck_le_iff _ _ _).2
      intro p member ack before
      exact (precedingAck_le_iff _ _ _).1 (Nat.le_refl _) p member ack (by omega)
  have former : precedingAck history previous = old := by
    change maxAck (past ++ batch ++ future) previous 0 = _
    simp only [maxAck, List.foldl_append]
    change maxAck future previous (maxAck batch previous old) = old
    rw [maxAckStays batch previous old (fun p mem => (batchTimes p mem).1)]
    exact maxAckStays future previous old (fun p mem => Nat.le_trans ordered (futureTimes p mem))
  have currentBarrier : precedingAck history current = max old crossed := by
    change maxAck (past ++ batch ++ future) current 0 = _
    simp only [maxAck, List.foldl_append]
    change maxAck future current (maxAck batch current (precedingAck past current)) = _
    rw [maxAckStays future current _ futureTimes, samePast]
    have eq : maxAck batch current old = max old (maxAck batch current 0) := by
      rw [← maxAckSeed, Nat.max_zero]
    rw [eq, ← scanEqualsMax batch current 0 batchChronological
      (fun p mem => (batchTimes p mem).2) (fun _ _ => Nat.zero_le _)]
  change (crossed = 0 ↔ precedingAck history current = precedingAck history previous) ∧ _
  rw [former, currentBarrier]
  have crossedBound : crossed ≠ 0 → previous ≤ crossed := by
    intro positiveCrossed
    rcases scanNewestAckMember batch 0 with zero | ⟨p, mem, _, eq⟩
    · exact (positiveCrossed zero).elim
    · change crossed = p.timeSent at eq
      rw [eq]
      exact (batchTimes p mem).1
  constructor
  · constructor
    · intro zero
      rw [zero, Nat.max_zero]
    · intro same
      by_cases zero : crossed = 0
      · exact zero
      · have h : crossed ≤ old := same ▸ Nat.le_max_right old crossed
        have low := crossedBound zero
        omega
  · intro nonzero
    exact Nat.max_eq_right (Nat.le_trans (Nat.le_of_lt oldBound) (crossedBound nonzero))

private def beforeTime (time : Nat) (p : HistoryEntry) : Bool :=
  decide (p.timeSent < time)

theorem prefixBefore (history : List HistoryEntry) (time : Nat) :
    ∀ p ∈ history.takeWhile (beforeTime time), p.timeSent < time := by
  induction history with
  | nil => simp
  | cons head tail ih =>
    by_cases before : head.timeSent < time
    · simp only [List.takeWhile_cons, beforeTime, decide_eq_true_eq, before, if_true, List.mem_cons]
      intro p h
      exact h.elim (fun eq => eq.symm ▸ before) (ih p)
    · simp [beforeTime, before]

private theorem suffixAfter (history : List HistoryEntry) (time : Nat)
    (ordered : history.Pairwise (fun a b => a.timeSent ≤ b.timeSent)) :
    ∀ p ∈ history.dropWhile (beforeTime time), time ≤ p.timeSent := by
  induction history with
  | nil => simp
  | cons head tail ih =>
    have h := List.pairwise_cons.1 ordered
    by_cases before : head.timeSent < time
    · simpa only [List.dropWhile_cons, beforeTime, decide_eq_true_eq, before, if_true] using ih h.2
    · have bound := Nat.le_of_not_gt before
      simp only [List.dropWhile_cons, beforeTime, decide_eq_true_eq, before, if_false, List.mem_cons]
      intro p atOrAfter
      exact atOrAfter.elim (fun eq => eq.symm ▸ bound) (fun mem => Nat.le_trans bound (h.1 p mem))

private theorem dropPast (past pending : List HistoryEntry) (time : Nat)
    (allBefore : ∀ p ∈ past, p.timeSent < time) :
    (past ++ pending).dropWhile (beforeTime time) = pending.dropWhile (beforeTime time) := by
  induction past with
  | nil => rfl
  | cons head tail ih =>
    have h := allBefore head (by simp)
    simp only [List.cons_append, List.dropWhile_cons, beforeTime, decide_eq_true_eq, h, if_true]
    exact ih (fun p mem => allBefore p (List.mem_cons_of_mem _ mem))

private theorem prefixMembers (history : List HistoryEntry) (time : Nat) :
    ∀ p ∈ history.takeWhile (beforeTime time), p ∈ history := by
  intro p mem
  rw [← List.takeWhile_append_dropWhile (p := beforeTime time) (l := history)]
  exact List.mem_append_left _ mem

/-- The detector carries only the unread suffix, prior span endpoints, and
maximum span. Each iteration spends the eligible prefix of the unread history. -/
def cursorStep (state : List HistoryEntry × Option SpanSweep) (current : Nat) :
    List HistoryEntry × Option SpanSweep :=
  let batch := state.1.takeWhile (beforeTime current)
  let pending := state.1.dropWhile (beforeTime current)
  let crossed := scanNewestAck batch 0
  let span := match state.2 with
    | none => ⟨current, current, 0⟩
    | some prior =>
        let earliest := if crossed = 0 then prior.earliest
          else if prior.last = crossed then prior.last else current
        ⟨earliest, current, max prior.best (current - earliest)⟩
  (pending, some span)

private def CorrectCursor (history : List HistoryEntry)
    (state : List HistoryEntry × Option SpanSweep) : Prop :=
  state.1 = match state.2 with
    | none => history
    | some s => history.dropWhile (beforeTime s.last)

private theorem cursorStepInvariant (history : List HistoryEntry)
    (state : List HistoryEntry × Option SpanSweep) (current : Nat)
    (chronological : history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (correct : CorrectCursor history state)
    (ordered : ∀ s, state.2 = some s → s.last ≤ current)
    (positive : ∀ s, state.2 = some s → 0 < s.last) :
    (cursorStep state current).2 = spanStep history state.2 current ∧
      CorrectCursor history (cursorStep state current) := by
  obtain ⟨rest, old⟩ := state
  cases old with
  | none =>
    have eq : rest = history := correct
    subst rest
    exact ⟨rfl, rfl⟩
  | some old =>
    have eq : rest = history.dropWhile (beforeTime old.last) := correct
    subst rest
    let past := history.takeWhile (beforeTime old.last)
    let pending := history.dropWhile (beforeTime old.last)
    let batch := pending.takeWhile (beforeTime current)
    let future := pending.dropWhile (beforeTime current)
    let crossed := scanNewestAck batch 0
    have before := ordered old rfl
    have oldPositive := positive old rfl
    have splitOld : past ++ pending = history := List.takeWhile_append_dropWhile
    have splitNew : batch ++ future = pending := List.takeWhile_append_dropWhile
    have splitAll : past ++ batch ++ future = history := by
      rw [List.append_assoc, splitNew, splitOld]
    have allOrdered : (past ++ batch ++ future).Pairwise (fun a b => a.timeSent ≤ b.timeSent) :=
      splitAll.symm ▸ chronological
    have batchOrder := (List.pairwise_append.1 (List.pairwise_append.1 allOrdered).1).2.1
    have pendingOrder : pending.Pairwise (fun a b => a.timeSent ≤ b.timeSent) :=
      (List.pairwise_append.1 (splitOld.symm ▸ chronological :
        (past ++ pending).Pairwise (fun a b => a.timeSent ≤ b.timeSent))).2.1
    obtain ⟨preserved, actual⟩ := crossedAckBarrier past batch future old.last current before
      oldPositive batchOrder (prefixBefore history old.last)
      (fun p mem => ⟨suffixAfter history old.last chronological p (prefixMembers pending current p mem),
        prefixBefore pending current p mem⟩)
      (suffixAfter pending current pendingOrder)
    change (crossed = 0 ↔ precedingAck (past ++ batch ++ future) current =
        precedingAck (past ++ batch ++ future) old.last) at preserved
    change crossed ≠ 0 → precedingAck (past ++ batch ++ future) current = crossed at actual
    rw [splitAll] at preserved actual
    constructor
    · let chosen := if crossed = 0 then old.earliest
        else if old.last = crossed then old.last else current
      change some (⟨chosen, current, max old.best (current - chosen)⟩ : SpanSweep) =
        spanStep history (some old) current
      have chosenEq : chosen = (if precedingAck history current = precedingAck history old.last
          then old.earliest else if old.last = precedingAck history current then old.last else current) := by
        unfold chosen
        by_cases zero : crossed = 0
        · rw [if_pos zero, if_pos (preserved.1 zero)]
        · rw [if_neg zero, if_neg (mt preserved.2 zero), actual zero]
      rw [chosenEq]
      rfl
    · change pending.dropWhile (beforeTime current) = history.dropWhile (beforeTime current)
      rw [← splitOld, dropPast past pending current
        (fun p mem => Nat.lt_of_lt_of_le (prefixBefore history old.last p mem) before)]

private theorem cursorFoldCorrect (history : List HistoryEntry) (points : List Nat)
    (historyOrdered : history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (endpointOrder : points.Pairwise (· ≤ ·))
    (positive : ∀ t ∈ points, 0 < t) :
    let result := points.foldl cursorStep (history, none)
    result.2 = points.foldl (spanStep history) none ∧ CorrectCursor history result := by
  induction points using snocInduction with
  | empty => exact ⟨rfl, rfl⟩
  | snoc old current ih =>
    let state := old.foldl cursorStep (history, none)
    have part := List.pairwise_append.mp endpointOrder
    have oldPositive (t : Nat) (mem : t ∈ old) : 0 < t :=
      positive t (List.mem_append_left _ mem)
    obtain ⟨span, correct⟩ := ih part.1 oldPositive
    change state.2 = old.foldl (spanStep history) none at span
    have valid := foldInvariant history old part.1 oldPositive
    rw [← span] at valid
    have lastMember (s : SpanSweep) (present : state.2 = some s) : s.last ∈ old := by
      rw [present] at valid
      exact (show SweepInvariant history old s from valid).lastVisited
    obtain ⟨step, next⟩ := cursorStepInvariant history state current historyOrdered correct
      (fun s present => part.2.2 s.last (lastMember s present) current (by simp))
      (fun s present => oldPositive s.last (lastMember s present))
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨step.trans (congrArg (fun acc => spanStep history acc current) span), next⟩

/-- The advancing cursor computes the independently specified persistent
congestion span with no pairwise scan. -/
theorem spanCursor_correct (firstRTT : Nat) (history : List HistoryEntry)
    (lost : List Packet)
    (historyOrdered : history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : lost.Pairwise (fun a b => a.timeSent ≤ b.timeSent)) :
    let points := (lost.filter fun p => p.ackEliciting &&
      decide (firstRTT < p.timeSent)).map Packet.timeSent
    spanBest (points.foldl cursorStep (history, none)).2 =
      persistentCongestionSpan (some firstRTT) history lost := by
  let qualifies := fun p : Packet => p.ackEliciting && decide (firstRTT < p.timeSent)
  let points := (lost.filter qualifies).map Packet.timeSent
  have order : points.Pairwise (· ≤ ·) := List.pairwise_map.2 (lostOrdered.filter qualifies)
  have positive (t : Nat) (mem : t ∈ points) : 0 < t := by
    obtain ⟨p, member, rfl⟩ := List.mem_map.1 mem
    have hp : (p.ackEliciting && decide (firstRTT < p.timeSent)) = true :=
      (List.mem_filter.1 member).2
    have ht : firstRTT < p.timeSent := of_decide_eq_true (Bool.and_eq_true_iff.1 hp).2
    omega
  change spanBest (points.foldl cursorStep (history, none)).2 = _
  rw [(cursorFoldCorrect history points historyOrdered order positive).1]
  exact spanSweep_correct firstRTT history lost lostOrdered

def cursorSpan (firstRTT : Option Nat) (history : List HistoryEntry) (lost : List Packet) : Nat :=
  match firstRTT with
  | none => 0
  | some first =>
      let times := (lost.filter fun p => p.ackEliciting && decide (first < p.timeSent)).map Packet.timeSent
      spanBest (times.foldl cursorStep (history, none)).2

theorem cursorSpan_correct (firstRTT : Option Nat) (history : List HistoryEntry)
    (lost : List Packet)
    (historyOrdered : history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (lostOrdered : lost.Pairwise (fun a b => a.timeSent ≤ b.timeSent)) :
    cursorSpan firstRTT history lost = persistentCongestionSpan firstRTT history lost := by
  cases firstRTT with
  | none => rfl
  | some first => exact spanCursor_correct first history lost historyOrdered lostOrdered

end Quic.DetectLoss
