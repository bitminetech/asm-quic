import Proofs.QuicCrxCompactMemoryAlgebra

/- The register-independent range transformation shared by x86-64 and RV64. -/
namespace Quic.CrxCompact

open Quic.Baseline Quic.Reference.CrxCompact
open Quic.CrxCompact.MemoryAlgebra

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def shiftPair (m : Bytes) (p taken : Word) (first : Bool) : Bytes :=
  encodeWord (encodeWord m p (if first then 0 else word m p - taken))
    (offset p 8) (word m (offset p 8) - taken)

theorem adjacentWords (p : Word) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    offset (offset p 8) i ≠ offset p j := by
  rw [offsetAdd]
  intro eq
  have bits : BitVec.ofNat 64 (8+i) = BitVec.ofNat 64 j := by
    unfold offset at eq
    bv_omega
  have nat := congrArg BitVec.toNat bits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at nat
  omega

theorem readWordAfterOther (m : Bytes) (p q v : Word)
    (apart : ∀ i j, i < 8 → j < 8 → offset q i ≠ offset p j) :
    word (encodeWord m p v) q = word m q := by
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil,
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 0 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 1 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 2 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 3 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 4 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 5 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 6 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 7 j (by decide) hj)]

def shiftRest (space taken : Word) : Nat → Nat → Bytes → Bytes
  | 0, _, mem => mem
  | n+1, i, mem => shiftRest space taken n (i+1) (shiftPair mem (slotAt space (i+1)) taken false)

def slidePair (m : Bytes) (p q : Word) : Bytes :=
  encodeWord (encodeWord m p (word m q)) (offset p 8) (word m (offset q 8))

def slideRest (space : Word) : Nat → Nat → Bytes → Bytes
  | 0, _, mem => mem
  | n+1, i, mem => slideRest space n (i+1) (slidePair mem (slotAt space i) (slotAt space (i+1)))

def shiftedView (space taken : Word) (n : Nat) (m : Bytes) : Bytes :=
  shiftRest space taken n 0 (shiftPair m (slotAt space 0) taken true)

def shouldRetire (space : Word) (m : Bytes) : Prop :=
  word m (offset (slotAt space 0) 8) = 0#64

instance (space : Word) (m : Bytes) : Decidable (shouldRetire space m) :=
  inferInstanceAs (Decidable (word m (offset (slotAt space 0) 8) = 0#64))

def rewriteView (space taken : Word) (n : Nat) (m : Bytes) : Bytes :=
  let adjusted := shiftedView space taken n m
  if shouldRetire space adjusted then
    slideRest space n 0 (encodeWord adjusted (offset space countOffset) (BitVec.ofNat 64 n))
  else adjusted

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

def adjusted (space take : Word) (m : Bytes) (i : Nat) : Range :=
  let p := slotAt space i
  ⟨(if i = 0 then 0#64 else word m p - take).toNat, (word m (offset p 8) - take).toNat⟩

def finalSlots (r : Nat → Range) (n : Nat) (retire : Bool) : List Range :=
  (List.range (n+1)).map fun j => if retire && j < n then r (j+1) else r j

private theorem shiftPairView (m : Bytes) (space take : Word) (i : Nat) :
    shiftPair m (slotAt space i) take (decide (i = 0)) = encodeRange m space i (adjusted space take m i) := by
  unfold shiftPair encodeRange adjusted
  simp only [slotAt, offsetAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq, decide_eq_true_eq]
  rfl

private theorem shiftedValueOutside {k : Public} (geom : (spaceLoan k).Valid) {i j : Nat}
    (hi : i < 4) (hj : j < 4) (ne : j ≠ i) (m : Bytes) (r : Range) (take : Word) :
    adjusted k.space take (encodeRange m k.space i r) j = adjusted k.space take m j := by
  have lo := readEncodeRangeOther geom hi hj ne m r 0 (.inl rfl)
  rw [offsetZero] at lo
  simp [adjusted, lo, readEncodeRangeOther geom hi hj ne m r 8 (.inr rfl)]

theorem rewriteMetadata {k : Public} (geom : (spaceLoan k).Valid) (m : Bytes) (take : Word)
    (n : Nat) (hn : n < 4)
    (initialCount : word m (offset k.space countOffset) = BitVec.ofNat 64 (n+1)) :
    let firstEnd := word m (offset (slotAt k.space 0) 8) - take
    let retire := decide (firstEnd = 0#64)
    let count := if retire then n else n+1
    shouldRetire k.space (shiftedView k.space take n m) = (firstEnd = 0#64) ∧
    rewriteView k.space take n m =
      rangedSlots k.space (encodeWord m (offset k.space countOffset) (BitVec.ofNat 64 count))
        0 (finalSlots (adjusted k.space take m) n retire) := by
  dsimp only
  let r := adjusted k.space take m
  have first : shiftPair m (slotAt k.space 0) take true = encodeRange m k.space 0 (r 0) :=
    shiftPairView m k.space take 0
  have sh (a : Bytes) (j : Nat) (pos : 0 < j) :
      shiftPair a (slotAt k.space j) take false = encodeRange a k.space j (adjusted k.space take a j) := by
    have eq : decide (j = 0) = false := decide_eq_false (by omega)
    simpa only [eq] using shiftPairView a k.space take j
  have comm {i j : Nat} (ib : i < 4) (jb : j < 4) (ne : i ≠ j) (a : Bytes) (x y : Range) :
      encodeRange (encodeRange a k.space i x) k.space j y =
      encodeRange (encodeRange a k.space j y) k.space i x :=
    encodeRangesComm a k geom ib jb ne x y
  have over (i : Nat) (hi : i < 4) (a : Bytes) (x y : Range) :
      encodeRange (encodeRange a k.space i x) k.space i y = encodeRange a k.space i y :=
    encodeRangeOverwrite a k geom i hi x y
  have cnt (i : Nat) (hi : i < 4) (a : Bytes) (x : Range) (v : Word) :
      encodeWord (encodeRange a k.space i x) (offset k.space countOffset) v =
      encodeRange (encodeWord a (offset k.space countOffset) v) k.space i x :=
    encodeRangeCountComm a k geom i hi x v
  have slide (a : Bytes) (i j : Nat) (value : Range)
      (lo : word a (slotAt k.space j) = BitVec.ofNat 64 value.start)
      (hi : word a (offset (slotAt k.space j) 8) = BitVec.ofNat 64 value.stop) :
      slidePair a (slotAt k.space i) (slotAt k.space j) = encodeRange a k.space i value := by
    rw [slidePair, lo, hi, encodeRange, slotAt, offsetAdd]
  have unchangedCount := countStays m k.space (n+1) initialCount
  have nCases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have same (a : Bytes) (j : Nat) (q : Range) (d : Nat) (hd : d = 0 ∨ d = 8) :
      word (encodeRange a k.space j q) (offset (slotAt k.space j) d) =
        BitVec.ofNat 64 (if d = 0 then q.start else q.stop) := by
    rcases hd with rfl | rfl
    · simpa only [offsetZero, if_pos rfl] using (readEncodeRangeSame a k.space j q).1
    · exact (readEncodeRangeSame a k.space j q).2
  have different (a : Bytes) (i j : Nat) (hi : i < 4) (hj : j < 4) (ne : j ≠ i)
      (q : Range) (d : Nat) (hd : d = 0 ∨ d = 8) :=
    readEncodeRangeOther geom hi hj ne a q d hd
  have countLo (a : Bytes) (i : Nat) (hi : i < 4) (v : Word) :
      word (encodeWord a (offset k.space countOffset) v) (slotAt k.space i) =
        word a (slotAt k.space i) := by
    simpa only [offsetZero] using readEncodeCount geom hi (.inl rfl) a v
  have otherLo (a : Bytes) (i j : Nat) (hi : i < 4) (hj : j < 4) (ne : j ≠ i) (q : Range) :
      word (encodeRange a k.space i q) (slotAt k.space j) = word a (slotAt k.space j) := by
    simpa only [offsetZero] using different a i j hi hj ne q 0 (.inl rfl)
  have r0End : BitVec.ofNat 64 (r 0).stop = word m (offset (slotAt k.space 0) 8) - take := by
    change BitVec.ofNat 64 (word m (offset (slotAt k.space 0) 8) - take).toNat = _
    rw [BitVec.ofNat_toNat]
    rfl
  have retireEq : shouldRetire k.space (shiftedView k.space take n m) =
      (word m (offset (slotAt k.space 0) 8) - take = 0#64) := by
    unfold shouldRetire shiftedView
    rcases nCases with rfl | rfl | rfl | rfl <;>
      simp only [shiftRest, first, sh _ 1 (by decide), sh _ 2 (by decide), sh _ 3 (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 1 < 4) (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 2 < 4) (by decide),
        shiftedValueOutside geom (by decide : 1 < 4) (by decide : 2 < 4) (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 3 < 4) (by decide),
        shiftedValueOutside geom (by decide : 1 < 4) (by decide : 3 < 4) (by decide),
        shiftedValueOutside geom (by decide : 2 < 4) (by decide : 3 < 4) (by decide),
        different _ 3 0 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
        different _ 2 0 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
        different _ 1 0 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
        same _ 0 _ 8 (.inr rfl), if_neg (by decide : 8 ≠ 0), r0End]
  refine ⟨retireEq, ?_⟩
  unfold rewriteView
  dsimp only
  by_cases retired : word m (offset (slotAt k.space 0) 8) - take = 0#64
  · have yes : shouldRetire k.space (shiftedView k.space take n m) := retireEq ▸ retired
    simp only [if_pos yes, retired, decide_true, if_true]
    rcases nCases with rfl | rfl | rfl | rfl <;>
      simp only [shiftedView, shiftedValueOutside geom (by decide : 0 < 4) (by decide : 1 < 4) (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 2 < 4) (by decide),
        shiftedValueOutside geom (by decide : 1 < 4) (by decide : 2 < 4) (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 3 < 4) (by decide),
        shiftedValueOutside geom (by decide : 1 < 4) (by decide : 3 < 4) (by decide),
        shiftedValueOutside geom (by decide : 2 < 4) (by decide : 3 < 4) (by decide),
        shiftRest, first, sh _ 1 (by decide), sh _ 2 (by decide), sh _ 3 (by decide), slideRest,
        finalSlots, show List.range 1 = [0] from rfl, show List.range 2 = [0,1] from rfl,
        show List.range 3 = [0,1,2] from rfl, show List.range 4 = [0,1,2,3] from rfl,
        List.map_cons, List.map_nil, Bool.true_and, rangedSlots]
    all_goals try simp (config := {decide := true}) only [if_true, if_false, Nat.reduceAdd]
    · exact cnt 0 (by decide) _ _ _
    · rw [slide _ 0 1 (r 1)]
      · rw [cnt 1 (by decide),
          cnt 0 (by decide),
          comm (i:=1) (j:=0) (by decide) (by decide) (by decide),
          over 0 (by decide)]
      · rw [countLo _ 1 (by decide) _,
          (readEncodeRangeSame _ _ _ _).1]
      · rw [readEncodeCount geom (by decide : 1 < 4) (.inr rfl) _ _,
          (readEncodeRangeSame _ _ _ _).2]
    · rw [slide _ 0 1 (r 1)]
      rw [slide _ 1 2 (r 2)]
      · rw [cnt 2 (by decide),
          cnt 1 (by decide),
          cnt 0 (by decide),
          comm (i:=2) (j:=0) (by decide) (by decide) (by decide),
          comm (i:=1) (j:=0) (by decide) (by decide) (by decide),
          over 0 (by decide),
          comm (i:=2) (j:=1) (by decide) (by decide) (by decide),
          over 1 (by decide)]
      · rw [otherLo _ 0 2 (by decide) (by decide) (by decide) _,
          countLo _ 2 (by decide) _,
          (readEncodeRangeSame _ _ _ _).1]
      · rw [different _ 0 2 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          readEncodeCount geom (by decide : 2 < 4) (.inr rfl) _ _,
          (readEncodeRangeSame _ _ _ _).2]
      · rw [countLo _ 1 (by decide) _,
          otherLo _ 2 1 (by decide) (by decide) (by decide) _,
          (readEncodeRangeSame _ _ _ _).1]
      · rw [readEncodeCount geom (by decide : 1 < 4) (.inr rfl) _ _,
          different _ 2 1 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          (readEncodeRangeSame _ _ _ _).2]
    · rw [slide _ 0 1 (r 1)]
      rw [slide _ 1 2 (r 2)]
      rw [slide _ 2 3 (r 3)]
      · rw [cnt 3 (by decide),
          cnt 2 (by decide),
          cnt 1 (by decide),
          cnt 0 (by decide),
          comm (i:=3) (j:=0) (by decide) (by decide) (by decide),
          comm (i:=2) (j:=0) (by decide) (by decide) (by decide),
          comm (i:=1) (j:=0) (by decide) (by decide) (by decide),
          over 0 (by decide),
          comm (i:=3) (j:=1) (by decide) (by decide) (by decide),
          comm (i:=2) (j:=1) (by decide) (by decide) (by decide),
          over 1 (by decide),
          comm (i:=3) (j:=2) (by decide) (by decide) (by decide),
          over 2 (by decide)]
      · rw [otherLo _ 1 3 (by decide) (by decide) (by decide) _,
          otherLo _ 0 3 (by decide) (by decide) (by decide) _,
          countLo _ 3 (by decide) _,
          (readEncodeRangeSame _ _ _ _).1]
      · rw [different _ 1 3 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          different _ 0 3 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          readEncodeCount geom (by decide : 3 < 4) (.inr rfl) _ _,
          (readEncodeRangeSame _ _ _ _).2]
      · rw [otherLo _ 0 2 (by decide) (by decide) (by decide) _,
          countLo _ 2 (by decide) _,
          otherLo _ 3 2 (by decide) (by decide) (by decide) _,
          (readEncodeRangeSame _ _ _ _).1]
      · rw [different _ 0 2 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          readEncodeCount geom (by decide : 2 < 4) (.inr rfl) _ _,
          different _ 3 2 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          (readEncodeRangeSame _ _ _ _).2]
      · rw [countLo _ 1 (by decide) _,
          otherLo _ 3 1 (by decide) (by decide) (by decide) _,
          otherLo _ 2 1 (by decide) (by decide) (by decide) _,
          (readEncodeRangeSame _ _ _ _).1]
      · rw [readEncodeCount geom (by decide : 1 < 4) (.inr rfl) _ _,
          different _ 3 1 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          different _ 2 1 (by decide) (by decide) (by decide) _ 8 (.inr rfl),
          (readEncodeRangeSame _ _ _ _).2]
  · have no : ¬ shouldRetire k.space (shiftedView k.space take n m) := retireEq ▸ retired
    simp only [if_neg no, retired, decide_false, Bool.false_eq_true, if_false]
    rcases nCases with rfl | rfl | rfl | rfl <;>
      simp only [shiftedView, shiftedValueOutside geom (by decide : 0 < 4) (by decide : 1 < 4) (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 2 < 4) (by decide),
        shiftedValueOutside geom (by decide : 1 < 4) (by decide : 2 < 4) (by decide),
        shiftedValueOutside geom (by decide : 0 < 4) (by decide : 3 < 4) (by decide),
        shiftedValueOutside geom (by decide : 1 < 4) (by decide : 3 < 4) (by decide),
        shiftedValueOutside geom (by decide : 2 < 4) (by decide : 3 < 4) (by decide),
        shiftRest, first, sh _ 1 (by decide), sh _ 2 (by decide), sh _ 3 (by decide),
        finalSlots, show List.range 1 = [0] from rfl, show List.range 2 = [0,1] from rfl,
        show List.range 3 = [0,1,2] from rfl, show List.range 4 = [0,1,2,3] from rfl,
        List.map_cons, List.map_nil, Bool.false_and, Bool.false_eq_true, if_false, rangedSlots, unchangedCount] <;> rfl

end Quic.CrxCompact
