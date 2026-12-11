import Reference.QuicRangeRemove

namespace Quic.RangeRemove

abbrev ByteMemory := Nat → UInt8

def countOffset : Nat := 72
def spaceSize : Nat := 496

def slotAddress (space slot : Nat) : Nat := space + 80 + 16 * slot

/-- The byte result includes untouched storage, beyond the initialized active prefix. -/
def memoryAfter (mem : ByteMemory) (space count index : Nat) (address : Nat) : UInt8 :=
  if status count index = 0 then
    if space + countOffset ≤ address ∧ address < space + countOffset + 8 then
      UInt8.ofNat ((nextCount count index) / 256 ^ (address - (space + countOffset)))
    else if slotAddress space index ≤ address ∧ address < slotAddress space (count - 1) then
      mem (address + 16)
    else mem address
  else mem address

/-- At a loop head, only the preceding shift destinations have been changed. -/
def shiftedPrefix (old now : ByteMemory) (space index cursor : Nat) : Prop :=
  ∀ address,
    now address =
      if slotAddress space index ≤ address ∧ address < slotAddress space cursor then
        old (address + 16)
      else old address

def copySlot (mem : ByteMemory) (space cursor : Nat) : ByteMemory :=
  fun address =>
    if slotAddress space cursor ≤ address ∧ address < slotAddress space (cursor + 1) then
      mem (address + 16)
    else mem address

def storeCount (mem : ByteMemory) (space count : Nat) : ByteMemory :=
  fun address =>
    if space + countOffset ≤ address ∧ address < space + countOffset + 8 then
      UInt8.ofNat (count / 256 ^ (address - (space + countOffset)))
    else mem address

def copySlots (space cursor : Nat) (mem : ByteMemory) : Nat → ByteMemory
  | 0 => mem
  | fuel + 1 => copySlots space (cursor + 1) (copySlot mem space cursor) fuel

def remove (space count index : Nat) (mem : ByteMemory) : UInt64 × ByteMemory :=
  if count ≤ capacity ∧ index < count then
    (0, storeCount (copySlots space index mem (count - 1 - index)) space (count - 1))
  else (2, mem)

def LoopExpected : Prop :=
  ∀ (mem : ByteMemory) (space count index : Nat),
    (remove space count index mem).1 = status count index ∧
    ∀ address, (remove space count index mem).2 address = memoryAfter mem space count index address

end Quic.RangeRemove
