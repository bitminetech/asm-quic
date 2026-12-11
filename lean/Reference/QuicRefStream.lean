import Reference.QuicStreamAt

namespace Quic.RefStream

/-- Layout from the asm-quic frame reference and stream slot requirements. -/
def refSize : Nat := 16
def refGenerationOffset : Nat := 2
def refIndexOffset : Nat := 4
def streamGenerationOffset : Nat := 0
def streamUsedOffset : Nat := 4
def streamCountOffset : Nat := 936

/-- An out-of-range index never selects a slot. -/
def candidate (table count : BitVec 64) (index : BitVec 32) :
    Option (BitVec 64) :=
  if index.toNat < count.toNat then
    some (StreamAt.result table (index.setWidth 64))
  else
    none

/-- The slot's generation is compared with the generation stored in the ref. -/
def live (used generation : BitVec 32) (refGeneration : BitVec 16) : Bool :=
  used != 0 && (generation.setWidth 16 == refGeneration)

/-- Zero represents an unsuccessful lookup. A successful lookup is relative
    to the start of the state. The ABI status is always zero on valid entry. -/
def result (table count : BitVec 64) (index : BitVec 32)
    (refGeneration : BitVec 16) (slot : BitVec 64 → BitVec 32 × BitVec 32) :
    BitVec 64 :=
  match candidate table count index with
  | none => 0
  | some offset =>
    let (used, generation) := slot offset
    if live used generation refGeneration then offset else 0

end Quic.RefStream
