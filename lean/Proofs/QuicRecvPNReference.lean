import Expected.QuicRecvPNContract

namespace Quic.RecvPN

/-- A first matching position and its local range update. -/
inductive Update where
  | duplicate
  | insert (index : Nat)
  | lower (index : Nat)
  | raise (index : Nat)
  | bridge (index : Nat)
  deriving DecidableEq, Repr

def Update.next : Update → Update
  | .duplicate => .duplicate
  | .insert i => .insert (i + 1)
  | .lower i => .lower (i + 1)
  | .raise i => .raise (i + 1)
  | .bridge i => .bridge (i + 1)

def select (pn : Nat) : List Range → Update
  | [] => .insert 0
  | r :: rest =>
    if r.hi < pn then
      if r.hi + 1 = pn then .raise 0 else .insert 0
    else if r.lo ≤ pn then .duplicate
    else if pn + 1 = r.lo then
      match rest with
      | next :: _ => if next.hi + 1 = pn then .bridge 0 else .lower 0
      | [] => .lower 0
    else (select pn rest).next

def Update.record (pn : Nat) (ranges : List Range) : Update → List Range
  | .duplicate => ranges
  | .insert i => ranges.take i ++ ⟨pn, pn⟩ :: ranges.drop i
  | .lower i => ranges.modify i fun r => { r with lo := pn }
  | .raise i => ranges.modify i fun r => { r with hi := pn }
  | .bridge i =>
    ranges.take i ++
      match ranges.drop i with
      | r :: next :: rest => ⟨next.lo, r.hi⟩ :: rest
      | rest => rest

private theorem record_cons (pn : Nat) (r : Range) (rs : List Range) (u : Update) :
    u.next.record pn (r :: rs) = r :: u.record pn rs := by
  cases u <;> rfl

private theorem canon_tail {r : Range} {rs : List Range} :
    Canonical (r :: rs) → Canonical rs := by
  intro h
  exact ⟨fun x hx => h.1 x (List.mem_cons_of_mem r hx), (List.pairwise_cons.mp h.2).2⟩

private theorem noLowerDuplicate {r : Range} {rs : List Range} {pn : Nat}
    (h : Canonical (r :: rs)) (near : r.lo ≤ pn + 1) :
    rs.any (fun x => x.contains pn) = false := by
  rw [List.any_eq_false]
  intro x hx
  have gap := (List.pairwise_cons.mp h.2).1 x hx
  have hn : ¬ (x.lo ≤ pn ∧ pn ≤ x.hi) := by omega
  simp [Range.contains, hn]

theorem select_duplicate (ranges : List Range) (pn : Nat) (h : Canonical ranges) :
    decide (select pn ranges = .duplicate) = ranges.any (fun r => r.contains pn) := by
  induction ranges with
  | nil => rfl
  | cons r rs ih =>
    simp only [select, List.any_cons]
    split
    · rename_i above
      have wf := (h.1 r (by simp)).1
      have lower := noLowerDuplicate h (by omega : r.lo ≤ pn + 1)
      rw [lower]
      simp [Range.contains, show ¬ pn ≤ r.hi by omega]
      split <;> simp
    · rename_i notAbove
      split
      · rename_i inside
        simp [Range.contains, inside, show pn ≤ r.hi by omega]
      · rename_i below
        have noHere : r.contains pn = false := by simp [Range.contains, below]
        rw [noHere]
        split
        · rename_i adjacent
          rw [noLowerDuplicate h (by omega)]
          cases rs with
          | nil => rfl
          | cons next rest => by_cases joinNext : next.hi + 1 = pn <;> simp [joinNext]
        · have ht := ih (canon_tail h)
          rw [← ht]
          cases select pn rs <;> rfl

private def joinAt (pn : Nat) : List Range → List Range
  | [] => [⟨pn, pn⟩]
  | r :: rs =>
    if r.contains pn then r :: rs
    else if r.hi + 1 = pn then { r with hi := pn } :: rs
    else if pn + 1 = r.lo then
      match rs with
      | next :: remaining =>
        if next.hi + 1 = pn then ⟨next.lo, r.hi⟩ :: remaining
        else { r with lo := pn } :: rs
      | [] => [{r with lo := pn}]
    else ⟨pn,pn⟩ :: r :: rs

private theorem select_record (ranges : List Range) (pn : Nat) (h : Canonical ranges) :
    (select pn ranges).record pn ranges =
      ranges.takeWhile (fun r => decide (pn + 1 < r.lo)) ++
      joinAt pn (ranges.dropWhile (fun r => decide (pn + 1 < r.lo))) := by
  induction ranges with
  | nil => rfl
  | cons r rs ih =>
    have wf := (h.1 r (by simp)).1
    by_cases past : pn + 1 < r.lo
    · have notAbove : ¬ r.hi < pn := by omega
      have notInside : ¬ r.lo ≤ pn := by omega
      have notAdjacent : pn + 1 ≠ r.lo := by omega
      simp [select, past, notAbove, notInside, notAdjacent, record_cons, ih (canon_tail h)]
    · simp only [List.takeWhile_cons, List.dropWhile_cons, past, decide_false, Bool.false_eq_true,
        if_false, List.nil_append]
      unfold select joinAt
      by_cases above : r.hi < pn
      · have outside : r.contains pn = false := by
          simp [Range.contains, show ¬ pn ≤ r.hi by omega]
        simp only [above, if_true, outside, Bool.false_eq_true, if_false]
        split
        · simp [Update.record, *]
        · simp [Update.record, *, show pn + 1 ≠ r.lo by omega]
      · simp only [above, if_false]
        by_cases inside : r.lo ≤ pn
        · simp [inside, Range.contains, show pn ≤ r.hi by omega, Update.record]
        · have adjacent : pn + 1 = r.lo := by omega
          have otherSide : r.hi + 1 ≠ pn := by omega
          have outside : r.contains pn = false := by simp [Range.contains, inside]
          simp only [inside, if_false, adjacent, if_true, outside, Bool.false_eq_true, otherSide]
          cases rs with
          | nil => rfl
          | cons next remaining =>
            by_cases joins : next.hi + 1 = pn
            · simp [joins, Update.record]
            · simp [joins, Update.record]

theorem receive_selected {ranges : List Range} {pn : Nat}
    (h : Canonical ranges) :
    receive ranges.length ranges pn =
      if capacity < ranges.length then .invalid
      else if select pn ranges = .duplicate then .recorded true ranges
      else .recorded false (((select pn ranges).record pn ranges).take capacity) := by
  unfold receive
  rw [← select_duplicate ranges pn h]
  unfold withPacket
  rw [select_record ranges pn h]
  cases hd : ranges.dropWhile (fun r => decide (pn + 1 < r.lo)) with
  | nil => simp [joinAt, hd]
  | cons first rest => cases rest <;> simp [joinAt, hd]

end Quic.RecvPN
