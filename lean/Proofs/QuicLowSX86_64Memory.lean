import Proofs.QuicLowSX86_64Arithmetic

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.X86_64
open X86
open Quic.Baseline (Address)
open EthLib.Base.ByteOrder

syntax "eachBit" : tactic
macro_rules
| `(tactic| eachBit) =>
  `(tactic| (
    apply BitVec.eq_of_getLsbD_eq
    intro bit hbit
    have all : bit = 0 ∨ bit = 1 ∨ bit = 2 ∨ bit = 3 ∨ bit = 4 ∨ bit = 5 ∨ bit = 6 ∨ bit = 7 ∨ bit = 8 ∨ bit = 9 ∨ bit = 10 ∨ bit = 11 ∨ bit = 12 ∨ bit = 13 ∨ bit = 14 ∨ bit = 15 ∨ bit = 16 ∨ bit = 17 ∨ bit = 18 ∨ bit = 19 ∨ bit = 20 ∨ bit = 21 ∨ bit = 22 ∨ bit = 23 ∨ bit = 24 ∨ bit = 25 ∨ bit = 26 ∨ bit = 27 ∨ bit = 28 ∨ bit = 29 ∨ bit = 30 ∨ bit = 31 ∨ bit = 32 ∨ bit = 33 ∨ bit = 34 ∨ bit = 35 ∨ bit = 36 ∨ bit = 37 ∨ bit = 38 ∨ bit = 39 ∨ bit = 40 ∨ bit = 41 ∨ bit = 42 ∨ bit = 43 ∨ bit = 44 ∨ bit = 45 ∨ bit = 46 ∨ bit = 47 ∨ bit = 48 ∨ bit = 49 ∨ bit = 50 ∨ bit = 51 ∨ bit = 52 ∨ bit = 53 ∨ bit = 54 ∨ bit = 55 ∨ bit = 56 ∨ bit = 57 ∨ bit = 58 ∨ bit = 59 ∨ bit = 60 ∨ bit = 61 ∨ bit = 62 ∨ bit = 63 := by omega
    rcases all with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
    all_goals subst bit
  ))

private theorem byteSwap (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    Value.bswap .q (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := by
  have rows : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [Value.bswap, Value.byteRev, Value.trunc, Size.bytes, Size.mask, rows]
  eachBit <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat] <;>
    first | rfl | (repeat rw [BitVec.getElem_append]; simp)

theorem reverseWord (m : Mem) (p : Address) :
    Value.bswap .q (m.readSize .q p) = wordBE m.read p := by
  have readBytes : m.readSize .q p =
      m.read (p + 7#64) ++ m.read (p + 6#64) ++ m.read (p + 5#64) ++ m.read (p + 4#64) ++
      m.read (p + 3#64) ++ m.read (p + 2#64) ++ m.read (p + 1#64) ++ m.read p := by
    simp only [Mem.readSize, Size.bytes, Mem.readN, BitVec.add_assoc, BitVec.reduceAdd]
    generalize m.read p = b0
    generalize m.read (p + 1#64) = b1
    generalize m.read (p + 2#64) = b2
    generalize m.read (p + 3#64) = b3
    generalize m.read (p + 4#64) = b4
    generalize m.read (p + 5#64) = b5
    generalize m.read (p + 6#64) = b6
    generalize m.read (p + 7#64) = b7
    eachBit <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofNat] <;>
    first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  rw [readBytes, byteSwap]
  rfl

def readLimbs (m : Mem) (p : Address) : Limbs :=
  ⟨Value.bswap .q (m.readSize .q p), Value.bswap .q (m.readSize .q (address p 8)),
   Value.bswap .q (m.readSize .q (address p 16)), Value.bswap .q (m.readSize .q (address p 24))⟩

theorem readLimbsValue (m : Mem) (p : Address) :
    (readLimbs m p).value = ofBE (snapshot m.read p).toList := by
  unfold readLimbs
  rw [reverseWord, reverseWord, reverseWord, reverseWord]
  exact limbSnapshot _ _

end Quic.LowS.X86_64
