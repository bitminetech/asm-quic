namespace Quic.RecvPN

def capacity : Nat := 12

def spaceSize : Nat := 496

def countOffset : Nat := 72

def rangesOffset : Nat := 80

def pnLimit : Nat := 2 ^ 62

structure Range where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- Canonical ACK ranges are nonempty, descending, and separated by at least
one missing packet number. -/
def Canonical (ranges : List Range) : Prop :=
  (∀ r ∈ ranges, r.lo ≤ r.hi ∧ r.hi < pnLimit) ∧
  ranges.Pairwise (fun upper lower => lower.hi + 1 < upper.lo)

def Range.contains (r : Range) (pn : Nat) : Bool :=
  decide (r.lo ≤ pn ∧ pn ≤ r.hi)

/-- Add a singleton to the represented packet-number set, coalescing adjacent
ranges. Preserve the largest twelve ranges (RFC 9000 §13.2.3). The split
isolates the ranges strictly separated above the new packet. -/
def withPacket (ranges : List Range) (pn : Nat) : List Range :=
  let above := fun r : Range => decide (pn + 1 < r.lo)
  let head := ranges.takeWhile above
  let tail := ranges.dropWhile above
  let singleton : Range := ⟨pn, pn⟩
  let changed :=
    match tail with
    | [] => [singleton]
    | first :: rest =>
      if first.contains pn then tail
      else if first.hi + 1 = pn then { first with hi := pn } :: rest
      else if pn + 1 = first.lo then
        match rest with
        | next :: remaining =>
          if next.hi + 1 = pn then ⟨next.lo, first.hi⟩ :: remaining
          else { first with lo := pn } :: rest
        | [] => [{ first with lo := pn }]
      else singleton :: tail
  (head ++ changed).take capacity

inductive Outcome where
  | invalid
  | recorded (seen : Bool) (ranges : List Range)
  deriving DecidableEq, Repr

/-- The duplicate result refers to the currently retained ranges. The caller
owns any wider duplicate-detection or discarded-range policy. -/
def receive (count : Nat) (ranges : List Range) (pn : Nat) : Outcome :=
  if capacity < count then .invalid
  else if ranges.any (fun r => r.contains pn) then .recorded true ranges
  else .recorded false (withPacket ranges pn)

end Quic.RecvPN
