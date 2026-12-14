import Proofs.QuicCrxCompactTable
import Proofs.QuicCrxCompactReference

namespace Quic.CrxCompact
namespace Format

open Quic.Put24.Contract (Profile)
open Quic.Baseline Quic.Reference.CrxCompact
open Quic.CrxCompact.MemoryAlgebra

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def headerView (m : Bytes) (space origin : Word) : Bytes :=
  encodeWord (encodeWord m (offset space baseOffset) origin) (offset space takenOffset) 0

def payloadView (m : Bytes) (block : Word) (taken length : Nat) : Bytes :=
  fun p =>
    let i := (p-block).toNat
    if i < length then m (offset block (taken+i)) else m p

def compactIntermediate (k : Public) (m : Bytes) (origin take : Word) (length : Nat) : Bytes :=
  payloadView (headerView m k.space (origin + take)) k.block take.toNat length

theorem wordCongr {m n : Bytes} {p : Word}
    (eq : ∀ i < 8, m (offset p i) = n (offset p i)) : word m p = word n p := by
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, eq 0 (by decide), eq 1 (by decide),
    eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide),
    eq 6 (by decide), eq 7 (by decide)]

theorem payloadOutside {k : Public} (valid : (blockLoan k).Valid)
    (m : Bytes) (p : Word) (taken len : Nat) (room : len ≤ capacity)
    (outer : ¬ (blockLoan k).Contains p) :
    payloadView m k.block taken len p = m p := by
  unfold payloadView
  dsimp only
  split
  · rename_i inside
    have pos : p = offset k.block (p-k.block).toNat := by
      unfold offset
      rw [BitVec.ofNat_toNat]
      bv_omega
    exfalso
    apply outer
    rw [pos]
    exact fitContains (offsetFits (blockLoan k) valid _ 1 (by show _ ≤ capacity; omega) (by decide) .read)
  · rfl

theorem disjointWriteAt {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (j : Nat)
    (lim : j+8 ≤ spaceSize) (v : Word) : encodeWord m (offset k.space j) v p = m p := by
  apply encodeWordUnchanged
  intro a h eq
  apply outer
  rw [eq, offsetAdd]
  exact fitContains (offsetFits (spaceLoan k) valid (j+a) 1
    (by show j+a+1 ≤ spaceSize; omega) (by decide) .read)

theorem headerOutside {k : Public} (valid : (spaceLoan k).Valid) {p : Word}
    (outer : ¬ (spaceLoan k).Contains p) (m : Bytes) (origin : Word) :
    headerView m k.space origin p = m p := by
  rw [headerView, disjointWriteAt valid outer _ takenOffset (by decide),
    disjointWriteAt valid outer _ baseOffset (by decide)]

theorem intermediateOutsideHeader {p : Profile} {img : LinkedImage} {k : Public} (g : Geometry p img k)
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

theorem middleSlot {p : Profile} {img : LinkedImage} {k : Public} (g : Geometry p img k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity)
    (i d : Nat) (hi : i < 4) (hd : d = 0 ∨ d = 8) :
    word (compactIntermediate k m origin take len) (offset (slotAt k.space i) d) =
      word m (offset (slotAt k.space i) d) := by
  apply wordCongr
  intro j hj
  rw [slotAt, offsetAdd, offsetAdd]
  apply intermediateOutsideHeader g _ _ _ _ lim <;>
    simp only [rangesOffset, countOffset, spaceSize] <;> rcases hd with h | h <;> omega

theorem middleCount {p : Profile} {img : LinkedImage} {k : Public} (g : Geometry p img k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity) :
    word (compactIntermediate k m origin take len) (offset k.space countOffset) =
      word m (offset k.space countOffset) := by
  apply wordCongr
  intro j hj
  rw [offsetAdd]
  exact intermediateOutsideHeader g _ _ _ _ lim _ (by omega)
    (by unfold countOffset spaceSize; omega)

def slotsAfter (input : Quic.Reference.CrxCompact.State) : List Range :=
  let output := (compact input).2.ranges
  output ++ if output.length < input.ranges.length then
    [(input.ranges.getLast?.map (shifted input.taken)).getD ⟨0,0⟩] else []

def formatAfter (k : Public) (base count : Nat) (slots : List Range) (m : Bytes) : Bytes :=
  rangedSlots k.space (encodeWord (headerView m k.space (BitVec.ofNat 64 base))
    (offset k.space countOffset) (BitVec.ofNat 64 count)) 0 slots

theorem expectedStatus (m : Bytes) (space block : Word) :
    (expected m space block).1 = BitVec.ofNat 64 (status (Quic.CrxCompact.decode m space block)) := by
  by_cases valid : status (Quic.CrxCompact.decode m space block) = 0
  · by_cases zero : (Quic.CrxCompact.decode m space block).taken = 0 <;> simp [expected, compact, valid, zero]
  · simp [expected, compact, valid]

theorem expectedView {k : Public} {m : Bytes}
    (good : status (Quic.CrxCompact.decode m k.space k.block) = 0)
    (take : (Quic.CrxCompact.decode m k.space k.block).taken ≠ 0) :
    let s := Quic.CrxCompact.decode m k.space k.block
    (expected m k.space k.block).2 =
      formatAfter k (s.base+s.taken) (compact s).2.ranges.length (slotsAfter s)
        (payloadView m k.block s.taken (endOf s.ranges-s.taken)) := by
  let s := Quic.CrxCompact.decode m k.space k.block
  change (expected m k.space k.block).2 =
    formatAfter k (s.base+s.taken) (compact s).2.ranges.length (slotsAfter s)
      (payloadView m k.block s.taken (endOf s.ranges-s.taken))
  have good' : status s = 0 := good
  have take' : s.taken ≠ 0 := take
  have run : (compact s).1 = 0 := by simp [compact, good', take']
  have base : (compact s).2.base = s.base + s.taken := by simp [compact, good', take']
  have payload : (fun a => if (a-k.block).toNat < endOf s.ranges-s.taken then
        ((compact s).2.block (a-k.block).toNat).toBitVec else m a) =
        payloadView m k.block s.taken (endOf s.ranges-s.taken) := by
    funext a
    unfold payloadView
    dsimp only
    have early : (status s ≠ 0 || s.taken == 0) = false := by simp [good', take']
    simp only [compact, early, Bool.false_eq_true, if_false]
    split
    · rename_i h
      change m (offset k.block ((a-k.block).toNat+s.taken)) = _
      rw [Nat.add_comm]
    · rfl
  have early : ((compact s).1 ≠ 0 || s.taken == 0) = false := by simp [run, take']
  unfold expected
  dsimp only
  change (if (compact s).1 ≠ 0 || s.taken == 0 then (_ : Word × Bytes) else _).2 = _
  simp only [early, Bool.false_eq_true, if_false]
  rw [payload, base]
  unfold formatAfter slotsAfter headerView
  exact (by simpa only [Nat.zero_add] using rangedSlotsFold k.space _ 0 _)

theorem basePayloadComm {p : Profile} {img : LinkedImage} {k : Public} (geom : Geometry p img k)
    (m : Bytes) (base : Word) (taken len : Nat) (room : taken+len ≤ capacity) :
    payloadView (headerView m k.space base) k.block taken len =
      headerView (payloadView m k.block taken len) k.space base := by
  funext a
  by_cases into : (a-k.block).toNat < len
  · have point (i : Nat) (hi : i < capacity) : ¬ (spaceLoan k).Contains (offset k.block i) := by
      intro loc
      exact geom.separation _ loc
        (fitContains (offsetFits (blockLoan k) geom.blockValid i 1 (by show _ ≤ capacity; omega) (by decide) .read))
    have src := point (taken+(a-k.block).toNat) (by omega)
    have dest : ¬ (spaceLoan k).Contains a := by
      have atOff : a = offset k.block (a-k.block).toNat := by
        unfold offset
        rw [BitVec.ofNat_toNat]
        bv_omega
      exact atOff ▸ point (a-k.block).toNat (by omega)
    rw [headerOutside geom.spaceValid dest]
    unfold payloadView
    simp only [if_pos into]
    exact headerOutside geom.spaceValid src _ _
  · have congr (x y : Bytes) (p v : Word) (h : x a = y a) :
        encodeWord x p v a = encodeWord y p v a := by
      unfold encodeWord
      dsimp only
      split <;> simp [h]
    have changeAt (x : Bytes) : payloadView x k.block taken len a = x a := if_neg into
    rw [changeAt]
    unfold headerView
    apply congr _ _ _ _
    apply congr _ _ _ _
    exact (changeAt m).symm

theorem rangeInputCons (m : Bytes) (space : Word) (n : Nat) :
    (List.range (n+1)).map (rangeAt m space) =
      rangeAt m space 0 :: (List.range n).map (fun j => rangeAt m space (j+1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

theorem outputSlots (raw : Quic.Reference.CrxCompact.State) (m : Bytes) (space : Word) (n : Nat) (bound : n < 4)
    (decoded : raw.ranges = (List.range (n+1)).map (rangeAt m space))
    (success : status raw = 0) (pos : raw.taken ≠ 0) :
    let gone := decide (raw.taken = (rangeAt m space 0).stop)
    let new := fun j => shifted raw.taken (rangeAt m space j)
    (compact raw).2.ranges.length = (if gone then n else n+1) ∧
      slotsAfter raw = finalSlots new n gone := by
  dsimp only
  have rows := decoded.trans (rangeInputCons m space n)
  unfold slotsAfter
  dsimp only
  rw [compactRanges rows success pos, rows]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  by_cases gone : raw.taken = (rangeAt m space 0).stop <;>
    rcases cases with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [gone, finalSlots, List.range_succ_eq_map]

end Format

end Quic.CrxCompact
