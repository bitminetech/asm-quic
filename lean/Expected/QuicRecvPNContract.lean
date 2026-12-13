import Reference.QuicRecvPN

namespace Quic.RecvPN

abbrev ByteMemory := Nat → UInt8

def readWord (mem : ByteMemory) (address : Nat) : Nat :=
  ((List.range 8).map (fun i => (mem (address + i)).toNat * 256 ^ i)).sum

def byteOf (word offset : Nat) : UInt8 :=
  UInt8.ofNat (word / 256 ^ offset)

def slotAddress (space slot : Nat) : Nat :=
  space + rangesOffset + 16 * slot

def decodeRange (mem : ByteMemory) (space slot : Nat) : Range :=
  let addr := slotAddress space slot
  ⟨readWord mem addr, readWord mem (addr + 8)⟩

def decode (mem : ByteMemory) (space count : Nat) : List Range :=
  (List.range count).map (decodeRange mem space)

/-- Only valid initialized ranges enter the application contract; an oversized
count has a separate rollback path that reads no endpoints. -/
def ValidInput (mem : ByteMemory) (space pn : Nat) : Prop :=
  let count := readWord mem (space + countOffset)
  readWord mem pn < pnLimit ∧
  (count ≤ capacity → Canonical (decode mem space count))

def result (mem : ByteMemory) (space pn : Nat) : Outcome :=
  let count := readWord mem (space + countOffset)
  receive count (decode mem space count) (readWord mem pn)

def status (outcome : Outcome) : UInt64 :=
  match outcome with
  | .invalid => 2
  | .recorded _ _ => 0

/-- An inactive slot retains its exact entry bytes, including the vacated
slot after a bridge. The output word is unwritten on failure. -/
def memoryAfter (mem : ByteMemory) (space seen : Nat) (outcome : Outcome)
    (address : Nat) : UInt8 :=
  match outcome with
  | .invalid => mem address
  | .recorded duplicate ranges =>
    if seen ≤ address ∧ address < seen + 8 then
      byteOf (if duplicate then 1 else 0) (address - seen)
    else if duplicate then mem address
    else if space + countOffset ≤ address ∧ address < space + countOffset + 8 then
      byteOf ranges.length (address - (space + countOffset))
    else
      let start := space + rangesOffset
      if start ≤ address then
        let relative := address - start
        match ranges[relative / 16]? with
        | none => mem address
        | some range =>
          let offset := relative % 16
          if offset < 8 then byteOf range.lo offset else byteOf range.hi (offset - 8)
      else mem address

end Quic.RecvPN
