import Proofs.QuicCrxCompactARM64SlideLoop
import Proofs.QuicCrxCompactSlotView

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192

theorem slotGeometry {os : OS} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) : SlotGeometry k.entry (slotAt k.space) := by
  refine ⟨slotSucc k.space, ?_, ?_⟩
  · intro i j c hi hj hc eq
    let code : Region := codeLoan (linkedImage os.profile) k
    have granted : code ∈ reads os.profile (linkedImage os.profile) k := by simp [code, reads]
    have valid := geom.readValid code granted
    have size : code.size = 288 := by cases os <;> rfl
    have hslot := slotInSpace geom.spaceValid hi hj
    have hcode := fitContains (offsetFits code valid c 1 (by omega) (by decide) .fetch)
    have baseEq : code.base = k.entry := rfl
    rw [baseEq] at hcode
    exact geom.spaceReadSeparate code granted _ hslot (eq ▸ hcode)
  · intro i j x y hi hj ne hx hy
    exact slotsDisjoint geom.spaceValid hi hj ne hx hy

theorem storeRangeWords (m : Memory) (p x y : Word) :
    (storeRange m p x y).read64 p = x ∧ (storeRange m p x y).read64 (offset p 8) = y := by
  unfold storeRange
  refine ⟨?_, read64Written _ _ _⟩
  rw [read64Unchanged, read64Written]
  intro i j hi hj eq
  rw [offsetAdd] at eq
  unfold offset at eq
  have eqv : BitVec.ofNat 64 i = BitVec.ofNat 64 (8+j) := by bv_omega
  have eqn := congrArg BitVec.toNat eqv
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8+j < 2^64 by omega)] at eqn
  omega

theorem storeRangeOutside (m : Memory) (p x y address : Word)
    (apart : ∀ i < 16, address ≠ offset p i) :
    (storeRange m p x y).read8 address = m.read8 address := by
  rw [storeRangeView, encodeWordUnchanged, encodeWordUnchanged]
  · exact fun i hi => apart i (by omega)
  · intro i hi
    rw [offsetAdd]
    exact apart (8+i) (by omega)

theorem shiftedTailOutside {slot : Nat → Word} {ranges : Nat → Word × Word} {taken : Word}
    (m : Memory) (i n : Nat) (address : Word)
    (apart : ∀ j k, i < j → j ≤ i+n → k < 16 → address ≠ offset (slot j) k) :
    (shiftedTail slot ranges taken m i n).read8 address = m.read8 address := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih =>
    unfold shiftedTail
    rw [ih]
    · exact storeRangeOutside _ _ _ _ _ (fun k h => apart (i+1) k (by omega) (by omega) h)
    · intro j k lo hi kBound
      exact apart j k (by omega) (by omega) kBound

theorem shiftedTailPick {base : Word} {slot : Nat → Word} {ranges : Nat → Word × Word} {taken : Word}
    (g : SlotGeometry base slot) (m : Memory) (i n j : Nat) (valid : i+n < 4) (jBound : j < 4) :
    let m' := shiftedTail slot ranges taken m i n
    let p := slot j
    if i < j ∧ j ≤ i+n then
      m'.read64 p = (ranges j).1-taken ∧ m'.read64 (offset p 8) = (ranges j).2-taken
    else m'.read64 p = m.read64 p ∧ m'.read64 (offset p 8) = m.read64 (offset p 8) := by
  induction n generalizing m i with
  | zero =>
    have h : ¬ (i < j ∧ j ≤ i) := by omega
    simp [shiftedTail, h]
  | succ n ih =>
    let updated := storeRange m (slot (i+1)) ((ranges (i+1)).1-taken) ((ranges (i+1)).2-taken)
    have rest := ih updated (i+1) (by omega)
    dsimp only at rest ⊢
    rw [shiftedTail]
    by_cases region : i+1 < j ∧ j ≤ i+1+n
    · rw [if_pos region] at rest
      rw [if_pos (by omega)]
      exact rest
    · rw [if_neg region] at rest
      by_cases first : j = i+1
      · subst j
        rw [if_pos (by omega), rest.1, rest.2]
        exact storeRangeWords _ _ _ _
      · have apart : ∀ x y, x < 16 → y < 16 → offset (slot j) x ≠ offset (slot (i+1)) y :=
          fun x y hx hy => g.separate j (i+1) x y jBound (by omega) first hx hy
        rw [if_neg (by omega), rest.1, rest.2]
        exact rangeWordsOutside _ _ _ _ _ apart

theorem slidTailOutside {slot : Nat → Word} {ranges : Nat → Word × Word}
    (m : Memory) (i n : Nat) (address : Word)
    (apart : ∀ j k, i ≤ j → j < i+n → k < 16 → address ≠ offset (slot j) k) :
    (slidTail slot ranges m i n).read8 address = m.read8 address := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih =>
    unfold slidTail
    rw [ih]
    · exact storeRangeOutside _ _ _ _ _ (fun k h => apart i k (by omega) (by omega) h)
    · intro j k lo hi kBound
      exact apart j k (by omega) (by omega) kBound

end Quic.CrxCompact.ARM64
