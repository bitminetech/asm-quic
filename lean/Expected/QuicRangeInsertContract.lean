import Reference.QuicRangeInsert

namespace Quic.RangeInsert

abbrev ByteMemory := Nat → UInt8

def countOffset : Nat := 72
def spaceSize : Nat := 496

def slotAddress (space slot : Nat) : Nat := space + 80 + 16 * slot

def Changed (space count index address : Nat) : Prop :=
  valid count index ∧ index < capacity ∧
    ((space + countOffset ≤ address ∧ address < space + countOffset + 8) ∨
      (slotAddress space index ≤ address ∧ address < slotAddress space (nextCount count index)))

/-- The byte result models the singleton, stable shift and count separately.
    All unrelated bytes keep their previous contents. -/
def memoryAfter (mem : ByteMemory) (space count index : Nat) (pn : UInt64)
    (address : Nat) : UInt8 :=
  if valid count index ∧ index < capacity then
    if space + countOffset ≤ address ∧ address < space + countOffset + 8 then
      UInt8.ofNat ((nextCount count index) / 256 ^ (address - (space + countOffset)))
    else if slotAddress space index ≤ address ∧ address < slotAddress space (index + 1) then
      UInt8.ofNat (pn.toNat / 256 ^ ((address - slotAddress space index) % 8))
    else if slotAddress space (index + 1) ≤ address ∧
        address < slotAddress space (nextCount count index) then
      mem (address - 16)
    else mem address
  else mem address

def shiftedSuffix (old now : ByteMemory) (space cursor last : Nat) : Prop :=
  ∀ address, now address =
    if slotAddress space (cursor + 1) ≤ address ∧
        address < slotAddress space (last + 1) then
      old (address - 16)
    else old address

def copySlot (mem : ByteMemory) (space cursor : Nat) : ByteMemory :=
  fun address =>
    if slotAddress space cursor ≤ address ∧ address < slotAddress space (cursor + 1) then
      mem (address - 16)
    else mem address

def storeCount (mem : ByteMemory) (space count : Nat) : ByteMemory :=
  fun address =>
    if space + countOffset ≤ address ∧ address < space + countOffset + 8 then
      UInt8.ofNat (count / 256 ^ (address - (space + countOffset)))
    else mem address

def storeSingleton (mem : ByteMemory) (space index : Nat) (pn : UInt64) : ByteMemory :=
  fun address =>
    if slotAddress space index ≤ address ∧ address < slotAddress space (index + 1) then
      UInt8.ofNat (pn.toNat / 256 ^ ((address - slotAddress space index) % 8))
    else mem address

def copySlots (space cursor : Nat) (mem : ByteMemory) : Nat → ByteMemory
  | 0 => mem
  | fuel + 1 => copySlots space (cursor - 1) (copySlot mem space cursor) fuel

def insert (space count index : Nat) (pn : UInt64) (mem : ByteMemory) : UInt64 × ByteMemory :=
  if valid count index then
    if index < capacity then
      let last := min count (capacity - 1)
      (0, storeCount (storeSingleton (copySlots space last mem (last - index)) space index pn)
        space (last + 1))
    else (0, mem)
  else (2, mem)

def LoopExpected : Prop :=
  ∀ (mem : ByteMemory) (space count index : Nat) (pn : UInt64),
    (insert space count index pn mem).1 = status count index ∧
    (insert space count index pn mem).2 = memoryAfter mem space count index pn

def CallerIndexExpected : Prop :=
  ∀ (count cursor : Nat), count ≤ capacity → cursor ≤ count →
    valid count (if cursor < count then cursor else count) ∧
    status count (if cursor < count then cursor else count) = 0

def FrameExpected : Prop :=
  ∀ (mem : ByteMemory) (space count index : Nat) (pn : UInt64) (address : Nat),
    (Changed space count index address → space ≤ address ∧ address < space + spaceSize) ∧
    (¬ Changed space count index address → memoryAfter mem space count index pn address = mem address)

end Quic.RangeInsert
