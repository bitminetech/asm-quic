namespace Quic.AddRef

/-- The fixed packet-construction record in asm-quic at
    32bb65744bf20f135a0dfeaef89d4cd7278254d6. -/
def capacity : Nat := 6
def countOffset : Nat := 48
def refsOffset : Nat := 64
def refSize : Nat := 16
def packetSize : Nat := refsOffset + capacity * refSize

def slotOffset (count : Nat) : Nat := refsOffset + count * refSize

structure FrameRef where
  kind : BitVec 8
  flags : BitVec 8
  generation : BitVec 16
  value : BitVec 32
  offsetLength : BitVec 64

/-- Width conversions preserve the original low bits of every scalar argument. -/
def pack (kind flags generation value offsetLength : BitVec 64) : FrameRef :=
  ⟨kind.setWidth 8, flags.setWidth 8, generation.setWidth 16, value.setWidth 32, offsetLength⟩

def FrameRef.header (ref : FrameRef) : BitVec 64 :=
  ref.value ++ ref.generation ++ ref.flags ++ ref.kind

def littleEndianByte (word : BitVec 64) (i : Nat) : BitVec 8 :=
  (word >>> (8 * i)).setWidth 8

def FrameRef.byte (ref : FrameRef) (i : Nat) : BitVec 8 :=
  if i < 8 then littleEndianByte ref.header i else littleEndianByte ref.offsetLength (i - 8)

/-- Packet byte at offset `i` after a successful append. The count and the
    newly occupied slot are the only modified spans. -/
def append (before : Nat → BitVec 8) (count : Nat) (ref : FrameRef) (i : Nat) : BitVec 8 :=
  if countOffset ≤ i ∧ i < countOffset + 8 then
    littleEndianByte (BitVec.ofNat 64 (count + 1)) (i - countOffset)
  else if slotOffset count ≤ i ∧ i < slotOffset count + refSize then
    ref.byte (i - slotOffset count)
  else before i

end Quic.AddRef
