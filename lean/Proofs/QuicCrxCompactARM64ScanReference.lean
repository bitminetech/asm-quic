import Proofs.QuicCrxCompactARM64ScanLoop
import Proofs.QuicCrxCompactSlotView

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact

def rangeWords (m : Memory) (space : Word) (i : Nat) : Word × Word :=
  (m.read64 (slotAt space i), m.read64 (offset (slotAt space i) 8))

def toRange (r : Word × Word) : Range := ⟨r.1.toNat, r.2.toNat⟩

def rangeSeries (ranges : Nat → Word × Word) (i : Nat) : Nat → List Range
  | 0 => []
  | n+1 => toRange (ranges i) :: rangeSeries ranges (i+1) n

theorem rangeSeriesLength (ranges : Nat → Word × Word) (i n : Nat) :
    (rangeSeries ranges i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [rangeSeries, ih]

theorem rangeSeriesMap (ranges : Nat → Word × Word) (i n : Nat) :
    rangeSeries ranges i n = (List.range n).map (fun j => toRange (ranges (i+j))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp [rangeSeries, List.range_succ_eq_map, ih, Nat.add_comm 1, Nat.add_assoc]

theorem decodedHeader (m : Memory) (space block : Word)
    (count : (m.read64 (offset space countOffset)).toNat ≤ 4) :
    let input := decode m.read8 space block
    input.base = (m.read64 (offset space baseOffset)).toNat ∧
    input.taken = (m.read64 (offset space takenOffset)).toNat ∧
    input.ranges = rangeSeries (rangeWords m space) 0 (m.read64 (offset space countOffset)).toNat := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [decode, read64Layout]
  · simp [decode, read64Layout]
  · rw [rangeSeriesMap]
    simp only [decode, read64Layout, Nat.min_eq_right (by omega : (m.read64 (offset space countOffset)).toNat ≤ 5)]
    apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    simp [show i < 4 from by omega, toRange, rangeWords, rangeAt, read64Layout, slotAt, offsetAdd]

theorem scanEndReference (ranges : Nat → Word × Word) (i n : Nat) :
    let first := toRange (ranges i)
    let tail := rangeSeries ranges (i+1) n
    scanLoopEnd ranges i (ranges i).2 n =
      if separated (first :: tail) && tail.all (fun r => r.start < r.stop)
      then some (ranges (i+n)).2 else none := by
  induction n generalizing i with
  | zero => simp [scanLoopEnd, rangeSeries, separated]
  | succ n ih =>
    rw [scanLoopEnd, rangeSeries]
    have recursive := ih (i+1)
    dsimp only at recursive
    rw [recursive]
    simp only [separated, List.all_cons, toRange]
    by_cases gap : (ranges (i+1)).1.toNat ≤ (ranges i).2.toNat <;>
      by_cases width : (ranges (i+1)).2.toNat ≤ (ranges (i+1)).1.toNat <;>
      simp [gap, width, Nat.not_lt.mpr, Nat.lt_of_not_ge, Nat.add_comm 1, Nat.add_assoc,
        Bool.and_assoc, Bool.and_comm]

theorem rangeSeriesEnd (ranges : Nat → Word × Word) (i n : Nat) :
    endOf (rangeSeries ranges i (n+1)) = (ranges (i+n)).2.toNat := by
  induction n generalizing i with
  | zero => simp [rangeSeries, endOf, toRange]
  | succ n ih =>
    have step := ih (i+1)
    simp only [rangeSeries] at step ⊢
    simpa [endOf, Nat.add_assoc, Nat.add_comm 1] using step

theorem scanEndMonotone (ranges : Nat → Word × Word) (i n : Nat) (before endWord : Word)
    (accepted : scanLoopEnd ranges i before n = some endWord) :
    before.toNat ≤ endWord.toNat := by
  induction n generalizing i before with
  | zero =>
    have eq : before = endWord := Option.some.inj accepted
    rw [eq]
    exact Nat.le_refl _
  | succ n ih =>
    unfold scanLoopEnd at accepted
    dsimp only at accepted
    split at accepted
    · contradiction
    · rename_i good
      have bound := ih (i+1) (ranges (i+1)).2 accepted
      omega

end Quic.CrxCompact.ARM64
