namespace Quic.RangesRemove

abbrev ByteMemory := Nat → UInt8

/-- The stream slot provides a fixed lost or acknowledged range list. -/
def supportedCapacity (capacity : Nat) : Prop := capacity = 4 ∨ capacity = 6

def listSize (capacity : Nat) : Nat := 8 + 16 * capacity

def slotAddress (list slot : Nat) : Nat := list + 8 + 16 * slot

/-- The low byte stores the count. The other seven header bytes store metadata. -/
def count (mem : ByteMemory) (list : Nat) : Nat := (mem list).toNat

def status (count index capacity : Nat) : UInt64 :=
  if count ≤ capacity ∧ index < count then 0 else 2

/-- Stable deletion copies each following active entry one slot left. The
    vacated slot and all other bytes retain their original values. -/
def byteAfter (mem : ByteMemory) (list index capacity address : Nat) : UInt8 :=
  let entries := count mem list
  if status entries index capacity = 0 then
    if address = list then UInt8.ofNat (entries - 1)
    else if slotAddress list index ≤ address ∧ address < slotAddress list (entries - 1) then
      mem (address + 16)
    else mem address
  else mem address

end Quic.RangesRemove
