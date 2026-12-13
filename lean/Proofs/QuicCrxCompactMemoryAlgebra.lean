import Proofs.QuicCrxCompactSlotView

namespace Quic.CrxCompact.MemoryAlgebra

open Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def rangedSlots (space : Word) (m : Bytes) (i : Nat) : List Range → Bytes
  | [] => m
  | r::tail => rangedSlots space (encodeRange m space i r) (i+1) tail

theorem rangedSlotsFold (space : Word) (m : Bytes) (i : Nat) (slots : List Range) :
    (List.range slots.length).foldl (fun state j =>
      encodeRange state space (i+j) (slots[j]?.getD ⟨0,0⟩)) m =
    rangedSlots space m i slots := by
  induction slots generalizing i m with
  | nil => rfl
  | cons r tail ih =>
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.foldl_cons, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero,
      List.foldl_map, List.getElem?_cons_succ, rangedSlots]
    rw [← ih]
    congr
    funext a j
    congr 1
    omega

theorem encodeWordOverwrite (m : Bytes) (p x y : Word) :
    encodeWord (encodeWord m p x) p y = encodeWord m p y := by
  funext a
  unfold encodeWord
  dsimp only
  by_cases h : (a-p).toNat < 8 <;> simp only [h, if_true, if_false]

theorem encodeRangeOverwrite (m : Bytes) (k : Public) (valid : (spaceLoan k).Valid)
    (i : Nat) (h : i < 4) (x y : Range) :
    encodeRange (encodeRange m k.space i x) k.space i y = encodeRange m k.space i y := by
  unfold encodeRange
  let a := offset k.space (rangesOffset+16*i)
  let b := offset k.space (rangesOffset+16*i+8)
  have diff : ∀ j l, j < 8 → l < 8 → offset b j ≠ offset a l := by
    intro j l hj hl
    unfold a b
    rw [offsetAdd, offsetAdd]
    apply splitSpaceOffsets valid <;> simp only [rangesOffset, spaceSize] <;> omega
  rw [encodeWordDisjoint b a diff, encodeWordOverwrite, encodeWordOverwrite]

theorem encodeRangeCountComm (m : Bytes) (k : Public) (valid : (spaceLoan k).Valid)
    (i : Nat) (h : i < 4) (r : Range) (count : Word) :
    encodeWord (encodeRange m k.space i r) (offset k.space countOffset) count =
      encodeRange (encodeWord m (offset k.space countOffset) count) k.space i r := by
  unfold encodeRange
  have diff (s j l : Nat) (hs : s < 16) (hj : j < 8) (hl : l < 8) :
      offset (offset k.space (rangesOffset+16*i+s)) j ≠ offset (offset k.space countOffset) l := by
    rw [offsetAdd, offsetAdd]
    apply splitSpaceOffsets valid <;> simp only [rangesOffset, countOffset, spaceSize] <;> omega
  rw [encodeWordDisjoint (offset k.space (rangesOffset+16*i+8)) (offset k.space countOffset) (fun j l hj hl => diff 8 j l (by decide) hj hl)]
  rw [encodeWordDisjoint (offset k.space (rangesOffset+16*i)) (offset k.space countOffset) (fun j l hj hl => by simpa only [Nat.add_zero] using diff 0 j l (by decide) hj hl)]

theorem encodeRangesComm (m : Bytes) (k : Public) (valid : (spaceLoan k).Valid)
    {i j : Nat} (ib : i < 4) (jb : j < 4) (different : i ≠ j) (r q : Range) :
    encodeRange (encodeRange m k.space i r) k.space j q =
      encodeRange (encodeRange m k.space j q) k.space i r := by
  unfold encodeRange
  have split (s t x y : Nat) (hs : s = 0 ∨ s = 8) (ht : t = 0 ∨ t = 8)
      (hx : x < 8) (hy : y < 8) :
      offset (offset k.space (rangesOffset+16*i+s)) x ≠
        offset (offset k.space (rangesOffset+16*j+t)) y := by
    rw [offsetAdd, offsetAdd]
    apply splitSpaceOffsets valid <;> simp only [rangesOffset, spaceSize] <;> omega
  have a0b0 := fun x y hx hy => split 0 0 x y (.inl rfl) (.inl rfl) hx hy
  have a8b0 := fun x y hx hy => split 8 0 x y (.inr rfl) (.inl rfl) hx hy
  have a0b8 := fun x y hx hy => split 0 8 x y (.inl rfl) (.inr rfl) hx hy
  have a8b8 := fun x y hx hy => split 8 8 x y (.inr rfl) (.inr rfl) hx hy
  simp only [Nat.add_zero] at a0b0 a8b0 a0b8
  rw [encodeWordDisjoint _ _ a8b0, encodeWordDisjoint _ _ a0b0,
    encodeWordDisjoint _ _ a8b8, encodeWordDisjoint _ _ a0b8]

theorem wordExtract (m : Bytes) (a : Word) (i : Nat) (bound : i < 8) :
    (word m a >>> (8*i)).truncate 8 = m (offset a i) := by
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases positions with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 <;>
    rw [‹i = _›] <;>
    simp only [word, show List.range 8 = [0,1,2,3,4,5,6,7] from rfl, List.foldl_cons, List.foldl_nil] <;>
    (apply BitVec.eq_of_getLsbD_eq
     intro k hk
     have pos : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
     rcases pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       simp (config := {decide := true}) only [show (0 : Word) = 0#64 from rfl, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
         BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge,
         Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Bool.true_and,
         Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_or, Bool.or_false,
         decide_true, decide_false])

theorem countStays (m : Bytes) (space : Word) (count : Nat)
    (input : word m (offset space countOffset) = BitVec.ofNat 64 count) :
    encodeWord m (offset space countOffset) (BitVec.ofNat 64 count) = m := by
  rw [← input]
  funext p
  unfold encodeWord
  dsimp only
  split
  · rename_i h
    let i := (p-offset space countOffset).toNat
    change (word m (offset space countOffset) >>> (8*i)).truncate 8 = m p
    have address : p = offset (offset space countOffset) i := by
      change p = offset space countOffset + BitVec.ofNat 64 (p-offset space countOffset).toNat
      rw [BitVec.ofNat_toNat]
      bv_omega
    calc
      _ = m (offset (offset space countOffset) i) := by
        exact wordExtract m (offset space countOffset) i h
      _ = m p := congrArg m address.symm
  · rfl

end Quic.CrxCompact.MemoryAlgebra
