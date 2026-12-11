import Reference.QuicRangesRemove

namespace Quic.RangesRemove

/-- Only preceding destinations have changed at a loop head. -/
def shiftedPrefix (old now : ByteMemory) (list index cursor : Nat) : Prop :=
  ∀ address,
    now address =
      if slotAddress list index ≤ address ∧ address < slotAddress list cursor then
        old (address + 16)
      else old address

def copySlot (mem : ByteMemory) (list cursor : Nat) : ByteMemory :=
  fun address =>
    if slotAddress list cursor ≤ address ∧ address < slotAddress list (cursor + 1) then
      mem (address + 16)
    else mem address

def storeCount (mem : ByteMemory) (list entries : Nat) : ByteMemory :=
  fun address => if address = list then UInt8.ofNat entries else mem address

def copySlots (list cursor : Nat) (mem : ByteMemory) : Nat → ByteMemory
  | 0 => mem
  | fuel + 1 => copySlots list (cursor + 1) (copySlot mem list cursor) fuel

def remove (list index capacity : Nat) (mem : ByteMemory) : UInt64 × ByteMemory :=
  let entries := count mem list
  if entries ≤ capacity ∧ index < entries then
    (0, storeCount (copySlots list index mem (entries - 1 - index)) list (entries - 1))
  else (2, mem)

def LoopExpected : Prop :=
  ∀ (mem : ByteMemory) (list index capacity : Nat),
    (remove list index capacity mem).1 = status (count mem list) index capacity ∧
    ∀ address, (remove list index capacity mem).2 address = byteAfter mem list index capacity address

end Quic.RangesRemove
