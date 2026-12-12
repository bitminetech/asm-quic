import Proofs.QuicConnFindReference
import Proofs.RISCV64LinuxRAM

namespace Quic.ConnFind.RISCV64

open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 8192

def wordByte (m : LinuxMapping) (base : Address) (offset : Nat) : Address :=
  (m.byteAt (base + BitVec.ofNat 64 offset)).setWidth 64

def wireIndex (m : LinuxMapping) (base : Address) : Address :=
  wordByte m base 0 ||| (wordByte m base 1 <<< (8 : Nat))

def upperWire (m : LinuxMapping) (base : Address) (count : Nat) : Address :=
  match count with
  | 0 => wordByte m base 7
  | n + 1 => (upperWire m base n <<< (8 : Nat)) ||| wordByte m base (6 - n)

private theorem pack_index (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b0.setWidth 64 ||| (b1.setWidth 64 <<< (8 : Nat))) =
      (((((((((((b7 +++ b6) +++ b5) +++ b4) +++ b3) +++ b2) +++ b1) +++ b0)) : BitVec 64).setWidth 16).setWidth 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append] <;> simp

theorem wire_index (m : LinuxMapping) (base : Address) :
    wireIndex m base = ((mappedBytes m base 8).setWidth 16).setWidth 64 := by
  simpa [wireIndex, wordByte, mappedBytes, BitVec.add_assoc] using
    pack_index (m.byteAt base) (m.byteAt (base + 1#64)) (m.byteAt (base + 2#64))
      (m.byteAt (base + 3#64)) (m.byteAt (base + 4#64)) (m.byteAt (base + 5#64))
      (m.byteAt (base + 6#64)) (m.byteAt (base + 7#64))

private theorem pack_word (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (((((((((((b7.setWidth 64 <<< (8 : Nat)) ||| b6.setWidth 64) <<< (8 : Nat)) ||| b5.setWidth 64) <<< (8 : Nat)) ||| b4.setWidth 64) <<< (8 : Nat)) ||| b3.setWidth 64) <<< (8 : Nat)) ||| b2.setWidth 64) <<< (16 : Nat)) ||| (b0.setWidth 64 ||| (b1.setWidth 64 <<< (8 : Nat))) =
    ((((((((b7 +++ b6) +++ b5) +++ b4) +++ b3) +++ b2) +++ b1) +++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append] <;> simp

theorem wire_word (m : LinuxMapping) (base : Address) :
    (upperWire m base 5 <<< (16 : Nat)) ||| wireIndex m base = mappedBytes m base 8 := by
  simpa [upperWire, wireIndex, wordByte, mappedBytes, BitVec.add_assoc] using
    pack_word (m.byteAt base) (m.byteAt (base + 1#64)) (m.byteAt (base + 2#64))
      (m.byteAt (base + 3#64)) (m.byteAt (base + 4#64)) (m.byteAt (base + 5#64))
      (m.byteAt (base + 6#64)) (m.byteAt (base + 7#64))

end Quic.ConnFind.RISCV64
