import Proofs.QuicCrxCompactX86Outside
import Proofs.QuicCrxCompactMemoryAlgebra

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.CrxCompact.MemoryAlgebra

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem wordEncode (m : Bytes) (p v : Word) : word (encodeWord m p v) p = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j := i / 8
  let b := i % 8
  have jSmall : j < 8 := by unfold j; omega
  have bSmall : b < 8 := by unfold b; omega
  have loc : 8*j+b = i := by unfold j b; omega
  have eq := (wordExtract (encodeWord m p v) p j jSmall).trans (encodeWordAt m p v jSmall)
  have bits := congrArg (fun (w : BitVec 8) => w.getLsbD b) eq
  simpa only [BitVec.getLsbD_setWidth, bSmall, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight, loc] using bits

theorem readEncodeRangeSame (m : Bytes) (space : Word) (i : Nat) (r : Range) :
    word (encodeRange m space i r) (slotAt space i) = BitVec.ofNat 64 r.start ∧
    word (encodeRange m space i r) (offset (slotAt space i) 8) = BitVec.ofNat 64 r.stop := by
  unfold encodeRange
  rw [← show offset (slotAt space i) 8 = offset space (rangesOffset+16*i+8) by rw [slotAt, offsetAdd]]
  constructor
  · rw [readWordAfterOther _ _ _ _ (fun a b ha hb => (adjacentWords _ b a hb ha).symm)]
    exact wordEncode _ _ _
  · exact wordEncode _ _ _

theorem readEncodeRangeOther {k : Public} (geom : (spaceLoan k).Valid) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (ne : j ≠ i) (m : Bytes) (r : Range) (d : Nat)
    (hd : d = 0 ∨ d = 8) :
    word (encodeRange m k.space i r) (offset (slotAt k.space j) d) =
      word m (offset (slotAt k.space j) d) := by
  have sep (a b : Nat) (ha : a < 8) (hb : b < 8) :
      offset (offset (slotAt k.space j) d) a ≠ offset (slotAt k.space i) b := by
    rw [offsetAdd]
    exact slotsDisjoint geom hj hi ne (by rcases hd with h | h <;> omega) (by omega)
  have sep' (a b : Nat) (ha : a < 8) (hb : b < 8) :
      offset (offset (slotAt k.space j) d) a ≠ offset (offset (slotAt k.space i) 8) b := by
    rw [offsetAdd, offsetAdd]
    exact slotsDisjoint geom hj hi ne (by rcases hd with h | h <;> omega) (by omega)
  unfold encodeRange
  rw [← show offset (slotAt k.space i) 8 = offset k.space (rangesOffset+16*i+8) by rw [slotAt, offsetAdd]]
  exact (readWordAfterOther _ _ _ _ sep').trans (readWordAfterOther _ _ _ _ sep)

theorem readEncodeCount {k : Public} (geom : (spaceLoan k).Valid) {i d : Nat}
    (hi : i < 4) (hd : d = 0 ∨ d = 8) (m : Bytes) (v : Word) :
    word (encodeWord m (offset k.space countOffset) v) (offset (slotAt k.space i) d) =
      word m (offset (slotAt k.space i) d) := by
  apply readWordAfterOther
  intro a b ha hb
  rw [slotAt, offsetAdd, offsetAdd, offsetAdd]
  apply splitSpaceOffsets geom <;>
    simp only [rangesOffset, countOffset, spaceSize] <;> rcases hd with h | h <;> omega

theorem intermediateOutsideHeader {os : OS} {k : Public} (g : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity)
    (i : Nat) (hi : countOffset ≤ i) (hi' : i < spaceSize) :
    compactIntermediate k m origin take len (offset k.space i) = m (offset k.space i) := by
  have inside : (spaceLoan k).Contains (offset k.space i) :=
    fitContains (offsetFits (spaceLoan k) g.spaceValid i 1 (by change i+1 ≤ spaceSize; omega) (by decide) .read)
  have apart : ¬ (blockLoan k).Contains (offset k.space i) :=
    fun block => g.separation _ inside block
  unfold compactIntermediate
  rw [payloadOutside g.blockValid _ _ _ _ lim apart]
  unfold headerView
  rw [encodeWordUnchanged, encodeWordUnchanged]
  all_goals
    intro j hj
    rw [offsetAdd]
    apply splitSpaceOffsets g.spaceValid <;>
      simp only [takenOffset, baseOffset, countOffset, spaceSize] at * <;> omega

theorem middleSlot {os : OS} {k : Public} (g : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity)
    (i d : Nat) (hi : i < 4) (hd : d = 0 ∨ d = 8) :
    word (compactIntermediate k m origin take len) (offset (slotAt k.space i) d) =
      word m (offset (slotAt k.space i) d) := by
  apply wordCongr
  intro j hj
  rw [slotAt, offsetAdd, offsetAdd]
  apply intermediateOutsideHeader (os := os) g _ _ _ _ lim <;>
    simp only [rangesOffset, countOffset, spaceSize] <;> rcases hd with h | h <;> omega

theorem middleCount {os : OS} {k : Public} (g : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity) :
    word (compactIntermediate k m origin take len) (offset k.space countOffset) =
      word m (offset k.space countOffset) := by
  apply wordCongr
  intro j hj
  rw [offsetAdd]
  exact intermediateOutsideHeader (os := os) g _ _ _ _ lim _ (by omega)
    (by unfold countOffset spaceSize; omega)

end Quic.CrxCompact.X86_64
