import Proofs.QuicCrxCompactGeometry

namespace Quic.CrxCompact

open Quic.Baseline Quic.Reference.CrxCompact

def slotAt (space : Word) (i : Nat) : Word := offset space (rangesOffset+16*i)

theorem slotSucc (space : Word) (i : Nat) : slotAt space (i+1) = offset (slotAt space i) 16 := by
  unfold slotAt
  rw [offsetAdd]
  congr 1

theorem slotInSpace {k : Public} (valid : (spaceLoan k).Valid) {i j : Nat}
    (count : i < 4) (width : j < 16) :
    (spaceLoan k).Contains (offset (slotAt k.space i) j) := by
  rw [slotAt, offsetAdd]
  exact fitContains (offsetFits (spaceLoan k) valid (rangesOffset+16*i+j) 1
    (by change rangesOffset+16*i+j+1 ≤ spaceSize; unfold rangesOffset spaceSize; omega) (by decide) .read)

theorem slotsDisjoint {k : Public} (valid : (spaceLoan k).Valid) {i j x y : Nat}
    (iBound : i < 4) (jBound : j < 4) (diff : i ≠ j) (xBound : x < 16) (yBound : y < 16) :
    offset (slotAt k.space i) x ≠ offset (slotAt k.space j) y := by
  intro eq
  have exactSize : k.space.toNat + spaceSize ≤ 2^64 := valid
  rw [slotAt, slotAt, offsetAdd, offsetAdd] at eq
  have num := congrArg BitVec.toNat eq
  unfold rangesOffset spaceSize at *
  rw [offsetNat k.space _ (by omega), offsetNat k.space _ (by omega)] at num
  omega

theorem splitSpaceOffsets {k : Public} (valid : (spaceLoan k).Valid)
    {i j : Nat} (ib : i < spaceSize) (jb : j < spaceSize) (diff : i ≠ j) :
    offset k.space i ≠ offset k.space j := by
  intro eq
  have exactSize : k.space.toNat + spaceSize ≤ 2^64 := valid
  have num := congrArg BitVec.toNat eq
  rw [offsetNat k.space _ (by omega), offsetNat k.space _ (by omega)] at num
  omega

theorem encodeWordUnchanged (m : Bytes) (p v address : Word)
    (outside : ∀ j < 8, address ≠ offset p j) : encodeWord m p v address = m address := by
  unfold encodeWord
  dsimp only
  split
  · rename_i h
    have addr : address = offset p (address-p).toNat := by
      unfold offset
      rw [BitVec.ofNat_toNat]
      bv_omega
    exact False.elim (outside _ h addr)
  · rfl

theorem encodeWordAt (m : Bytes) (p v : Word) {i : Nat} (small : i < 8) :
    encodeWord m p v (offset p i) = (v >>> (8 * i)).truncate 8 := by
  unfold encodeWord offset
  have sub : p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i := by bv_omega
  rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega), if_pos small]

theorem encodeWordDisjoint (a b : Word)
    (apart : ∀ i j, i < 8 → j < 8 → offset a i ≠ offset b j)
    (m : Bytes) (x y : Word) :
    encodeWord (encodeWord m a x) b y = encodeWord (encodeWord m b y) a x := by
  funext p
  by_cases ha : (p-a).toNat < 8
  · have eq : p = offset a (p-a).toNat := by unfold offset; rw [BitVec.ofNat_toNat]; bv_omega
    rw [encodeWordUnchanged _ _ _ _ (fun i hi => eq ▸ apart _ _ ha hi)]
    unfold encodeWord
    rw [if_pos ha, if_pos ha]
  · unfold encodeWord
    simp only [if_neg ha]

theorem checkedWordSub (a b : Word) (sub : b.toNat ≤ a.toNat) :
    a-b = BitVec.ofNat 64 (a.toNat-b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have aBound := a.isLt
  have bBound := b.isLt
  have eq : 2^64 - b.toNat + a.toNat = a.toNat - b.toNat + 2^64 := by omega
  rw [eq, Nat.add_mod_right]

end Quic.CrxCompact
