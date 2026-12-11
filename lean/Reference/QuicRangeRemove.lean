namespace Quic.RangeRemove

def capacity : Nat := 12

def status (count index : Nat) : UInt64 :=
  if count ≤ capacity ∧ index < count then 0 else 2

/-- RFC 9000 Section 13.2 describes acknowledgment and retention of packet ranges.
    Delete the selected range with stable ordering. Slots vacated by deletion
    remain initialized and keep their previous contents. -/
def nextCount (count index : Nat) : Nat :=
  if status count index = 0 then count - 1 else count

def sourceSlot (count index slot : Nat) : Nat :=
  if status count index = 0 ∧ index ≤ slot ∧ slot + 1 < count then slot + 1 else slot

def rangesAfter (count index : Nat) (ranges : Nat → α) (slot : Nat) : α :=
  ranges (sourceSlot count index slot)

end Quic.RangeRemove
