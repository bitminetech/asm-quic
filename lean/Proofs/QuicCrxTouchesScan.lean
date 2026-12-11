import Expected.QuicCrxTouches

namespace Quic.CrxTouches

open Quic.Reference.CrxTouches

/-- An inspection records which endpoint branches executed for an active pair. -/
inductive Inspection where
  | afterQuery
  | beforeQuery
  | touch
  | exhausted
  deriving DecidableEq

def scan (query : Interval) : List Interval → List Inspection × Word
  | [] => ([.exhausted], 0)
  | pair :: rest =>
    if query.stop < pair.start then
      let (trace, word) := scan query rest
      (.afterQuery :: trace, word)
    else if pair.stop < query.start then
      let (trace, word) := scan query rest
      (.beforeQuery :: trace, word)
    else
      ([.touch], 1)

theorem scan_result (query : Interval) (pairs : List Interval) :
    (scan query pairs).2 = result query pairs := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    simp only [scan, result, touches, List.any_cons]
    by_cases after : query.stop < pair.start
    · simp [after, BitVec.not_le.mpr after, ih, result, touches]
    · by_cases before : pair.stop < query.start
      · simp [after, before, BitVec.not_le.mpr before, ih, result, touches]
      · simp [after, before, show pair.start ≤ query.stop from Nat.le_of_not_gt after,
          show query.start ≤ pair.stop from Nat.le_of_not_gt before]

theorem scan_bound (query : Interval) (pairs : List Interval) :
    (scan query pairs).1.length ≤ pairs.length + 1 := by
  induction pairs with
  | nil => simp [scan]
  | cons pair rest ih =>
    simp only [scan]
    split
    · simp only [List.length_cons]; omega
    · split
      · simp only [List.length_cons]; omega
      · simp

theorem scan_public
    (args : Registered.Inputs) (left right : Registered.Bytes)
    (same : Registered.PublicInputs left right args) :
    scan (Registered.interval left args.query) (Registered.received left args.ranges) =
      scan (Registered.interval right args.query) (Registered.received right args.ranges) := by
  obtain ⟨count, pairs, query⟩ := same
  rw [query]
  congr 1
  unfold Registered.received
  rw [← count]
  apply List.map_congr_left
  intro i hi
  exact pairs i (List.mem_range.mp hi)

end Quic.CrxTouches
