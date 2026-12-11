namespace Quic.RangeInsert

def capacity : Nat := 12

def valid (count index : Nat) : Prop := count ≤ capacity ∧ index ≤ count

instance (count index : Nat) : Decidable (valid count index) :=
  inferInstanceAs (Decidable (count ≤ capacity ∧ index ≤ count))

def status (count index : Nat) : UInt64 :=
  if valid count index then 0 else 2

def nextCount (count index : Nat) : Nat :=
  if valid count index then min (count + 1) capacity else count

/-- Retain the first twelve ranges after inserting the singleton.
    RFC 9000 Section 13.2 describes the acknowledgment bookkeeping. -/
def rangesAfter (count index : Nat) (pn : α) (ranges : Nat → α × α)
    (slot : Nat) : α × α :=
  if valid count index ∧ slot < nextCount count index then
    if slot = index then (pn, pn)
    else if index < slot then ranges (slot - 1)
    else ranges slot
  else ranges slot

end Quic.RangeInsert
