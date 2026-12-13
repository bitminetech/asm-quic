import Reference.QuicCrxCompact
import Expected.QuicPut24Contract

namespace Quic.CrxCompact

open Quic.Reference.CrxCompact
open Quic.Baseline

abbrev Word := BitVec 64
abbrev Bytes := Address → BitVec 8

/-- Packet number space layout pinned in include/state.inc and include/quic.inc. -/
def spaceSize : Nat := 496
def baseOffset : Nat := 400
def takenOffset : Nat := 408
def countOffset : Nat := 416
def rangesOffset : Nat := 424

def offset (a : Address) (n : Nat) : Address := a + BitVec.ofNat 64 n

def word (m : Bytes) (a : Address) : Word :=
  (List.range 8).foldl (fun w i =>
    w ||| ((m (offset a i)).zeroExtend 64 <<< (8 * i))) 0

def rangeAt (m : Bytes) (space : Address) (i : Nat) : Range :=
  ⟨(word m (offset space (rangesOffset + 16 * i))).toNat,
   (word m (offset space (rangesOffset + 16 * i + 8))).toNat⟩

def decode (m : Bytes) (space block : Address) : State :=
  ⟨(word m (offset space baseOffset)).toNat,
   (word m (offset space takenOffset)).toNat,
   (List.range (min 5 (word m (offset space countOffset)).toNat)).map
      (fun i => if i < 4 then rangeAt m space i else ⟨0, 0⟩),
   fun i => UInt8.ofBitVec (m (offset block i))⟩

/-- Metadata alone is public. The packet keys, inactive range slots and all
    CRYPTO bytes, including bytes in gaps and unused room, remain private. -/
def PublicMetadata (a b : Bytes) (space : Address) : Prop :=
  word a (offset space baseOffset) = word b (offset space baseOffset) ∧
  word a (offset space takenOffset) = word b (offset space takenOffset) ∧
  word a (offset space countOffset) = word b (offset space countOffset) ∧
  ∀ i, i < 4 → i < (word a (offset space countOffset)).toNat →
    rangeAt a space i = rangeAt b space i

def encodeWord (m : Bytes) (a value : Word) : Bytes := fun addr =>
  let i := (addr - a).toNat
  if i < 8 then (value >>> (8 * i)).truncate 8 else m addr

def encodeRange (m : Bytes) (space : Address) (i : Nat) (r : Range) : Bytes :=
  encodeWord (encodeWord m (offset space (rangesOffset + 16 * i)) (BitVec.ofNat 64 r.start))
    (offset space (rangesOffset + 16 * i + 8)) (BitVec.ofNat 64 r.stop)

def expected (m : Bytes) (space block : Address) : Word × Bytes :=
  let input := decode m space block
  let (code, result) := compact input
  if code ≠ 0 || input.taken == 0 then (BitVec.ofNat 64 code, m)
  else
    let moved := fun a =>
      if (a - block).toNat < endOf input.ranges - input.taken
      then (result.block (a - block).toNat).toBitVec else m a
    let metadata := encodeWord (encodeWord (encodeWord moved (offset space baseOffset)
        (BitVec.ofNat 64 result.base)) (offset space takenOffset) 0)
        (offset space countOffset) (BitVec.ofNat 64 result.ranges.length)
    let slots := result.ranges ++
      if result.ranges.length < input.ranges.length
      then [(input.ranges.getLast?.map (shifted input.taken)).getD ⟨0, 0⟩] else []
    (0, (List.range slots.length).foldl (fun state i =>
      encodeRange state space i (slots[i]?.getD ⟨0, 0⟩)) metadata)

end Quic.CrxCompact
