import Requirements.QuicHistoryReserve

namespace Quic.HistoryReserve

theorem eligible_iff {first : Nat} {packet : Endpoint} :
    Eligible (some first) packet ↔
      packet.live = true ∧ packet.ackEliciting = true ∧ first < packet.time := by
  simp [Eligible]

theorem retained_iff {first : Option Nat} {ring : List Endpoint}
    {history : List Entry} {entry : Entry} :
    entry ∈ mandatorySuffix first ring history ↔ entry ∈ history ∧ Keep first ring entry := by
  cases first <;> simp [mandatorySuffix, Keep, Eligible, List.any_eq_true, and_assoc]

def qualified (first : Option Nat) (p : Endpoint) : Bool :=
  match first with
  | none => false
  | some sample => p.live && p.ackEliciting && decide (sample < p.time)

theorem qualified_iff {first : Option Nat} {p : Endpoint} :
    qualified first p = true ↔ Eligible first p := by
  cases first <;> simp [qualified, Eligible, and_assoc]

/-- Linear traversal returns the first qualifying send time. -/
def firstQualified (first : Option Nat) : List Endpoint → Option Nat
  | [] => none
  | p :: tail => if qualified first p then some p.time else firstQualified first tail

theorem first_qualified_cutoff {first : Option Nat} {ring : List Endpoint}
    (ordered : ring.Pairwise fun a b => a.time ≤ b.time) (entry : Entry) :
    (∃ cutoff ∈ firstQualified first ring, cutoff < entry.time) ↔ Keep first ring entry := by
  induction ring with
  | nil => simp [firstQualified, Keep]
  | cons p tail ih =>
    obtain ⟨earlier, tailOrdered⟩ := List.pairwise_cons.mp ordered
    by_cases q : qualified first p
    · have yes := qualified_iff.mp q
      simp only [firstQualified, q, if_true, Option.mem_some_iff]
      change (∃ cutoff, p.time = cutoff ∧ cutoff < entry.time) ↔ _
      constructor
      · rintro ⟨cutoff, rfl, h⟩
        exact ⟨p, List.mem_cons_self, yes, h⟩
      · rintro ⟨other, mem, _, inside⟩
        refine ⟨p.time, rfl, ?_⟩
        rcases List.mem_cons.mp mem with same | later
        · simpa [same] using inside
        · exact Nat.lt_of_le_of_lt (earlier _ later) inside
    · have no : ¬ Eligible first p := fun h => q (qualified_iff.mpr h)
      simp only [firstQualified, q, Bool.false_eq_true, if_false]
      rw [ih tailOrdered]
      constructor
      · rintro ⟨other, mem, eligible, inside⟩
        exact ⟨other, List.mem_cons_of_mem _ mem, eligible, inside⟩
      · rintro ⟨other, mem, eligible, inside⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact False.elim (no eligible)
        · exact ⟨other, later, eligible, inside⟩

private theorem sorted_filter_suffix (cutoff : Nat) (history : List Entry)
    (sorted : history.Pairwise fun a b => a.time ≤ b.time) :
    history.filter (fun e => decide (cutoff < e.time)) =
      history.dropWhile (fun e => decide (e.time ≤ cutoff)) := by
  induction history with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨earlier, sortedTail⟩ := List.pairwise_cons.mp sorted
    by_cases keep : cutoff < entry.time
    · have toKeep : ∀ e ∈ tail, (decide (cutoff < e.time)) = true := by
        intro e mem
        exact decide_eq_true (Nat.lt_of_lt_of_le keep (earlier e mem))
      have dropFalse : ¬ entry.time ≤ cutoff := by omega
      simp [keep, dropFalse, List.filter_eq_self.mpr toKeep]
    · have dropTrue : entry.time ≤ cutoff := by omega
      simp [keep, dropTrue, ih sortedTail]

theorem scans_retain_mandatory_suffix {first : Option Nat} {ring : List Endpoint}
    {history : List Entry} (ringOrdered : ring.Pairwise fun a b => a.time ≤ b.time)
    (historyOrdered : history.Pairwise fun a b => a.time ≤ b.time) :
    (match firstQualified first ring with
      | none => []
      | some cutoff => history.dropWhile (fun e => decide (e.time ≤ cutoff))) =
      mandatorySuffix first ring history := by
  have cutoffFor (e : Entry) := first_qualified_cutoff (first := first) ringOrdered e
  cases cutoff : firstQualified first ring with
  | none =>
    match h : mandatorySuffix first ring history with
    | [] => rfl
    | entry :: tail =>
      have key : entry ∈ mandatorySuffix first ring history := by simp [h]
      have inside := (cutoffFor entry).mpr (retained_iff.mp key).2
      simp [cutoff] at inside
  | some time =>
    change history.dropWhile (fun e => decide (e.time ≤ time)) = _

    rw [← sorted_filter_suffix time history historyOrdered]
    unfold mandatorySuffix
    congr 1
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have eq := cutoffFor e
    have iff : time < e.time ↔ Keep first ring e := by
      constructor
      · exact fun lt => eq.mp ⟨time, by simp [cutoff], lt⟩
      · intro keep
        obtain ⟨t, mem, lt⟩ := eq.mpr keep
        simp [cutoff] at mem
        simpa [mem] using lt
    rw [iff]
    cases first <;> simp [Keep, Eligible, List.any_eq_true, and_assoc]

theorem preserves_ack_barrier (first : Option Nat) (ring : List Endpoint)
    (history : List Entry) (low : Endpoint) (high : Nat)
    (mem : low ∈ ring) (eligible : Eligible first low) :
    AckBarrier low.time high (mandatorySuffix first ring history) ↔
    AckBarrier low.time high history := by
  constructor
  · rintro ⟨entry, retained, acked, inside, before⟩
    exact ⟨entry, (retained_iff.mp retained).1, acked, inside, before⟩
  · rintro ⟨entry, original, acked, inside, before⟩
    exact ⟨entry, retained_iff.mpr ⟨original, low, mem, eligible, inside⟩, acked, inside, before⟩

theorem no_old_barrier_for_new_endpoint (now low high : Nat) (history : List Entry)
    (later : now ≤ low) (old : ∀ p ∈ history, p.time ≤ now) :
    ¬ AckBarrier low high history := by
  rintro ⟨entry, mem, _, h, _⟩
  have := old entry mem
  omega

theorem successful_capacity {history out : History} {first : Option Nat}
    {ring : List Endpoint} {slots : Nat} {order : Option Nat}
    (ok : reserve history first ring slots order = some out) :
    out.entries.length + slots ≤ out.capacity := by
  unfold reserve at ok
  split at ok
  next room =>
    cases ok
    exact room
  next =>
    dsimp at ok
    split at ok
    next room =>
      cases ok
      exact room
    next =>
      cases order with
      | none => simp at ok
      | some order =>
        simp only [Option.bind_some] at ok
        split at ok
        next room =>
          cases ok
          exact room
        next => simp at ok

theorem requested_bytes_fit (heap slots capacity retained : Nat)
    (heapBound : heap ≤ 2 ^ 40) (slotsBound : slots ≤ heap)
    (capBound : capacity * 24 ≤ heap) (retainedBound : retained ≤ capacity) :
    (retained + slots) * 24 + 16 < 2 ^ 64 := by
  omega

def stateBytes (connections streams heap : Nat) : Nat :=
  ((1480 + connections * 2520 + streams * 352 + 63) / 64) * 64 + heap

theorem supported_state_size (connections streams heap : Nat)
    (connectionsBound : connections < 65536) (streamsBound : streams ≤ 2 ^ 20)
    (heapBound : heap ≤ 2 ^ 40) :
    stateBytes connections streams heap < 2 ^ 41 := by
  unfold stateBytes
  omega

theorem descriptor_in_sent_block (order : Nat) (orderBounds : 7 ≤ order ∧ order ≤ 40) :
    let block := 2 ^ order
    let cap := (block - 16) / 128
    16 + 128 * cap + 24 ≤ block := by
  change 16 + 128 * ((2 ^ order - 16) / 128) + 24 ≤ 2 ^ order
  have power : 2 ^ order = 128 * 2 ^ (order - 7) := by
    have exponent : 7 + (order - 7) = order := by omega
    change 2 ^ order = 2 ^ 7 * 2 ^ (order - 7)
    rw [← Nat.pow_add, exponent]
  have positive : 0 < 2 ^ (order - 7) := Nat.pow_pos (by decide)
  omega

theorem ring_advance (head cursor cap : Nat)
    (positive : 0 < cap) :
    let current := (head + cursor) % cap
    (if current + 1 = cap then 0 else current + 1) = (head + (cursor + 1)) % cap := by
  change (if (head + cursor) % cap + 1 = cap then 0 else (head + cursor) % cap + 1) = _
  rw [show head + (cursor + 1) = (head + cursor) + 1 from by omega]
  rw [Nat.add_mod (head + cursor) 1 cap]
  by_cases singleton : cap = 1
  · simp [singleton, Nat.mod_one]
  · have one : 1 % cap = 1 := Nat.mod_eq_of_lt (by omega)
    rw [one]
    split
    next eq => rw [eq, Nat.mod_self]
    next ne =>
      have bound := Nat.mod_lt (head + cursor) positive
      exact (Nat.mod_eq_of_lt (by omega)).symm

/-- The whole current entry is loaded before any store. An in-place write
cannot reach the next unread source entry, even when the ranges overlap. -/
theorem compact_before_next_unread (base removed cursor : Nat) :
    base + 24 * cursor + 24 ≤ base + 24 * (removed + cursor + 1) := by
  omega

theorem extent_nonwrapping (stateAddress stateSize : Nat) (extent : Extent)
    (placement : stateAddress + stateSize ≤ 2 ^ 64) (fits : extent.Fits stateSize)
    (entry : Nat) (entryInBounds : entry < extent.bytes) :
    stateAddress + extent.start + entry < 2 ^ 64 := by
  unfold Extent.Fits at fits
  omega

theorem allocate_disjoint_from_ring {stateBytes heapBytes required : Nat}
    {heap ring old result : Extent} {order : Nat}
    (allocation : AllocationResult stateBytes heapBytes required heap [ring, old] result order) :
    result.Disjoint ring ∧ result.Disjoint old := by
  obtain ⟨_, _, _, _, _, _, _, _, _, disjoint⟩ := allocation
  exact ⟨disjoint _ (by simp), disjoint _ (by simp)⟩

end Quic.HistoryReserve
