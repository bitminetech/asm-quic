import Proofs.QuicCrxCompactARM64Expected

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def finalSlots (r : Nat → Range) (n : Nat) (retire : Bool) : List Range :=
  ((List.range (n+1)).map fun j => if retire && j < n then r (j+1) else r j)

theorem rangeSeriesStartsOne (r : Nat → Word × Word) (n : Nat) :
    rangeSeries r 1 n = (List.range n).map (fun j => toRange (r (j+1))) := by
  rw [rangeSeriesMap]
  congr
  funext j
  rw [Nat.add_comm]

theorem metadataFold {k : Public} (geom : (spaceLoan k).Valid)
    (m : Memory) (taken : Word) (ranges : Nat → Word × Word) (r : Nat → Range)
    (n : Nat) (hn : n < 4)
    (values : ∀ j ≤ n, adjustedWords ranges taken j = (BitVec.ofNat 64 (r j).start, BitVec.ofNat 64 (r j).stop))
    (initialCount : word m.read8 (offset k.space countOffset) = BitVec.ofNat 64 (n+1)) :
    let firstEnd := (ranges 0).2-taken
    let retire := decide (firstEnd = 0#64)
    let count := if retire then n else n+1
    let final := retiredRanges (shiftedRanges m k.space taken ranges n) k.space firstEnd
      (adjustedWords ranges taken) n
    final.read8 = rangedSlots k.space (encodeWord m.read8 (offset k.space countOffset) (BitVec.ofNat 64 count))
      0 (finalSlots r n retire) := by
  dsimp only
  let firstEnd := (ranges 0).2-taken
  have vp (j : Nat) (hi : j ≤ n) : (adjustedWords ranges taken j).1 = BitVec.ofNat 64 (r j).start :=
    congrArg Prod.fst (values j hi)
  have vs (j : Nat) (hi : j ≤ n) : (adjustedWords ranges taken j).2 = BitVec.ofNat 64 (r j).stop :=
    congrArg Prod.snd (values j hi)
  have store (a : Memory) (j : Nat) (hi : j ≤ n) :
      (storeRange a (slotAt k.space j) (adjustedWords ranges taken j).1
        (adjustedWords ranges taken j).2).read8 = encodeRange a.read8 k.space j (r j) := by
    rw [vp j hi, vs j hi, patchedRangeView]
  have old (a : Memory) :
      (storeRange a (slotAt k.space 0) 0 ((ranges 0).2-taken)).read8 = encodeRange a.read8 k.space 0 (r 0) :=
    store a 0 (by omega)
  have later (a : Memory) (j : Nat) (pos : 0 < j) (hi : j ≤ n) :
      (storeRange a (slotAt k.space j) ((ranges j).1-taken) ((ranges j).2-taken)).read8 =
        encodeRange a.read8 k.space j (r j) := by
    have nz := Nat.ne_of_gt pos
    simpa only [adjustedWords, if_neg nz] using store a j hi
  have slide (a : Memory) (j : Nat) (hi : j+1 ≤ n) :
      (storeRange a (slotAt k.space j) (adjustedWords ranges taken (j+1)).1
        (adjustedWords ranges taken (j+1)).2).read8 = encodeRange a.read8 k.space j (r (j+1)) := by
    rw [vp (j+1) hi, vs (j+1) hi, patchedRangeView]
  have comm {i j : Nat} (ib : i < 4) (jb : j < 4) (ne : i ≠ j)
      (a : Bytes) (x y : Range) :
      encodeRange (encodeRange a k.space i x) k.space j y =
      encodeRange (encodeRange a k.space j y) k.space i x :=
    encodeRangesComm a k geom ib jb ne x y
  have overwrite (i : Nat) (hi : i < 4) (a : Bytes) (x y : Range) :
      encodeRange (encodeRange a k.space i x) k.space i y =
      encodeRange a k.space i y := encodeRangeOverwrite a k geom i hi x y
  have moveCount (i : Nat) (hi : i < 4) (a : Bytes) (x : Range) (v : Word) :
      encodeWord (encodeRange a k.space i x) (offset k.space countOffset) v =
      encodeRange (encodeWord a (offset k.space countOffset) v) k.space i x :=
    encodeRangeCountComm a k geom i hi x v
  change (retiredRanges (shiftedRanges m k.space taken ranges n) k.space firstEnd
    (adjustedWords ranges taken) n).read8 =
    rangedSlots k.space (encodeWord m.read8 (offset k.space countOffset)
      (BitVec.ofNat 64 (if decide (firstEnd = 0#64) then n else n+1))) 0
      (finalSlots r n (decide (firstEnd = 0#64)))
  by_cases retire : firstEnd = 0#64
  · have df : decide (firstEnd = 0#64) = true := decide_eq_true retire
    have dec : decide ((ranges 0).2-taken = 0#64) = true := df
    have counts : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    simp only [retiredRanges, if_pos retire, df, dec, Bool.true_eq, if_true]
    rcases counts with rfl | rfl | rfl | rfl
    · simp only [slidTail, write64ByteView, shiftedRanges, shiftedTail, old,
        finalSlots, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil,
        Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_eq_true, if_false, rangedSlots]
      exact moveCount 0 (by decide) m.read8 (r 0) _
    · simp only [slidTail, shiftedRanges, shiftedTail]
      rw [slide _ 0 (by decide), write64ByteView, later _ 1 (by decide) (by decide), old]
      simp only [finalSlots, show List.range 2 = [0,1] from rfl, List.map_cons, List.map_nil,
        rangedSlots]
      simp (config := {decide := true}) only [Bool.true_and, if_true, if_false, Nat.reduceAdd]
      rw [moveCount 1 (by decide), moveCount 0 (by decide), comm (i:=1) (j:=0) (by decide) (by decide) (by decide),
        overwrite 0 (by decide)]
    · simp only [slidTail, shiftedRanges, shiftedTail]
      rw [slide _ 1 (by decide), slide _ 0 (by decide), write64ByteView,
        later _ 2 (by decide) (by decide), later _ 1 (by decide) (by decide), old]
      simp only [finalSlots, show List.range 3 = [0,1,2] from rfl, List.map_cons, List.map_nil, rangedSlots]
      simp (config := {decide := true}) only [Bool.true_and, if_true, if_false, Nat.reduceAdd]
      rw [moveCount 2 (by decide), moveCount 1 (by decide), moveCount 0 (by decide),
        comm (i:=2) (j:=0) (by decide) (by decide) (by decide),
        comm (i:=1) (j:=0) (by decide) (by decide) (by decide), overwrite 0 (by decide),
        comm (i:=2) (j:=1) (by decide) (by decide) (by decide), overwrite 1 (by decide)]
    · simp only [slidTail, shiftedRanges, shiftedTail]
      rw [slide _ 2 (by decide), slide _ 1 (by decide), slide _ 0 (by decide), write64ByteView,
        later _ 3 (by decide) (by decide), later _ 2 (by decide) (by decide), later _ 1 (by decide) (by decide), old]
      simp only [finalSlots, show List.range 4 = [0,1,2,3] from rfl, List.map_cons, List.map_nil, rangedSlots]
      simp (config := {decide := true}) only [Bool.true_and, if_true, if_false, Nat.reduceAdd]
      rw [moveCount 3 (by decide), moveCount 2 (by decide), moveCount 1 (by decide), moveCount 0 (by decide),
        comm (i:=3) (j:=0) (by decide) (by decide) (by decide),
        comm (i:=2) (j:=0) (by decide) (by decide) (by decide),
        comm (i:=1) (j:=0) (by decide) (by decide) (by decide), overwrite 0 (by decide),
        comm (i:=3) (j:=1) (by decide) (by decide) (by decide),
        comm (i:=2) (j:=1) (by decide) (by decide) (by decide), overwrite 1 (by decide),
        comm (i:=3) (j:=2) (by decide) (by decide) (by decide), overwrite 2 (by decide)]
  · have df : decide (firstEnd = 0#64) = false := decide_eq_false retire
    have dec : decide ((ranges 0).2-taken = 0#64) = false := df
    simp only [retiredRanges, if_neg retire, df, dec, Bool.false_eq_true, if_false,
      countStays _ _ _ initialCount, finalSlots, Bool.false_and]
    have counts : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases counts with rfl | rfl | rfl | rfl <;>
      simp only [shiftedRanges, shiftedTail, old, show List.range 1 = [0] from rfl,
        show List.range 2 = [0,1] from rfl, show List.range 3 = [0,1,2] from rfl,
        show List.range 4 = [0,1,2,3] from rfl, List.map_cons, List.map_nil, rangedSlots]
    · rw [later _ 1 (by decide) (by decide), old]
    · rw [later _ 2 (by decide) (by decide), later _ 1 (by decide) (by decide), old]
    · rw [later _ 3 (by decide) (by decide), later _ 2 (by decide) (by decide),
        later _ 1 (by decide) (by decide), old]

end Quic.CrxCompact.ARM64
