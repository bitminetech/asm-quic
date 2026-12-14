import Proofs.QuicCrxCompactRISCV64ReadSafety

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Quic.Reference.CrxCompact

/-- RV64 reads the range endpoints through the guest mapping. -/
def rangeWords (l : Load .linuxRV) (s : Guest) (i : Nat) : Word × Word :=
  (lowWord l s i, highWord l s i)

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

def scanLoopEnd (ranges : Nat → Word × Word) (i : Nat) (current : Word) : Nat → Option Word
  | 0 => some current
  | n+1 => let r := ranges (i+1)
    if r.1.toNat ≤ current.toNat ∨ r.2.toNat ≤ r.1.toNat then none
    else scanLoopEnd ranges (i+1) r.2 n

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
        Bool.and_comm]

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

def rangesGuardEnd (taken : Word) (ranges : Nat → Word × Word) : Nat → Option Word
  | 0 => some 0#64
  | n+1 =>
    let r := ranges 0
    if (firstRoute r.1 r.2 taken).2 = 56 then scanLoopEnd ranges 0 r.2 n else none

theorem rangesGuardReference (taken : Word) (ranges : Nat → Word × Word) (n : Nat) :
    let rs := rangeSeries ranges 0 n
    let pref := taken = 0#64 ∨ rs.head?.any (fun r => r.start == 0 && taken.toNat ≤ r.stop)
    let shape := rs.all (fun r => r.start < r.stop) = true ∧ separated rs = true ∧ pref
    ((rangesGuardEnd taken ranges n).isSome ↔ shape ∨ n = 0) ∧
    (∀ e, rangesGuardEnd taken ranges n = some e → e.toNat = endOf rs) := by
  cases n with
  | zero => simp [rangesGuardEnd, rangeSeries, endOf]
  | succ n =>
    let r := ranges 0
    have zero (v : Word) : v.toNat = 0 ↔ v = 0#64 :=
      ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
    have exactScan := scanEndReference ranges 0 n
    dsimp only at exactScan
    simp only [rangeSeries, rangesGuardEnd]
    change _ ∧ (∀ e, (if (firstRoute r.1 r.2 taken).2 = 56 then
      scanLoopEnd ranges 0 r.2 n else none) = some e → e.toNat = endOf (rangeSeries ranges 0 (n+1)))
    rw [exactScan]
    have endNat := rangeSeriesEnd ranges 0 n
    simp only [Nat.zero_add] at endNat
    by_cases h : (firstRoute r.1 r.2 taken).2 = 56
    · have first := (firstRouteOK r.1 r.2 taken).mp h
      constructor
      · have cond : (firstRoute (ranges 0).1 (ranges 0).2 taken).2 = 56 := h
        rw [if_pos cond]
        have nonemptyRange : (toRange (ranges 0)).start < (toRange (ranges 0)).stop := first.1
        have pref : taken = 0#64 ∨
            (((toRange (ranges 0) :: rangeSeries ranges (0+1) n).head?).any
              (fun r => r.start == 0 && taken.toNat ≤ r.stop)) = true := by
          simpa [toRange, zero] using first.2
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, nonemptyRange,
          true_and, pref, and_true, Nat.succ_ne_zero, or_false]
        split
        · rename_i ok
          have exact := ok
          exact ⟨fun _ => ⟨exact.2, exact.1⟩, fun _ => rfl⟩
        · rename_i bad
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro both
          exact bad ⟨both.2, both.1⟩
      · rw [if_pos h, endNat]
        split <;> simp_all
    · constructor
      · have cond : ¬ (firstRoute (ranges 0).1 (ranges 0).2 taken).2 = 56 := h
        rw [if_neg cond]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Nat.succ_ne_zero, or_false]
        rintro ⟨widths, _, contiguous⟩
        have width : (ranges 0).1.toNat < (ranges 0).2.toNat := by
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at widths
          exact widths.1
        have prefixReady : taken = 0#64 ∨ ((ranges 0).1 = 0#64 ∧ taken.toNat ≤ (ranges 0).2.toNat) := by
          simpa [toRange, zero] using contiguous
        exact h ((firstRouteOK r.1 r.2 taken).mpr ⟨width, prefixReady⟩)
      · simp [h]


def inputState (l : Load .linuxRV) (s : Guest) :=
  Quic.CrxCompact.decode (liveByte s s.machine) (key l s).space (key l s).block

theorem decodedRanges (small : (countWord l s).toNat ≤ 4) :
    (inputState l s).ranges = rangeSeries (rangeWords l s) 0 (countWord l s).toNat := by
  rw [rangeSeriesMap]
  change (List.range (min 5 (countWord l s).toNat)).map _ = _
  rw [Nat.min_eq_right (by omega)]
  apply List.map_congr_left
  intro i hi
  have active := List.mem_range.mp hi
  simp [show i < 4 from by omega, toRange, rangeWords, lowWord, highWord, slot, rangeAt, slotAt, offsetAdd]

def checkedEnd (l : Load .linuxRV) (s : Guest) :=
  rangesGuardEnd (takenWord l s) (rangeWords l s) (countWord l s).toNat

theorem validScan (small : (countWord l s).toNat ≤ 4) (pos : 0 < (countWord l s).toNat) :
    valid (inputState l s) = true ↔
      (checkedEnd l s).isSome = true ∧
      (baseWord l s).toNat + endOf (inputState l s).ranges ≤ maxCryptoOffset := by
  have scan := (rangesGuardReference (takenWord l s) (rangeWords l s) (countWord l s).toNat).1
  have zero : (takenWord l s).toNat = 0 ↔ takenWord l s = 0 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  have tk : (inputState l s).taken = (takenWord l s).toNat := rfl
  have base : (inputState l s).base = (baseWord l s).toNat := rfl
  rw [valid, contiguousPrefix, tk, base, decodedRanges small, rangeSeriesLength, checkedEnd, scan]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, small, true_and,
    Nat.ne_of_gt pos, or_false, zero, and_assoc]
  rfl

theorem checkedLast (small : (countWord l s).toNat ≤ 4) (hit : checkedEnd l s = some last) :
    last.toNat = endOf (inputState l s).ranges := by
  rw [decodedRanges small]
  exact (rangesGuardReference (takenWord l s) (rangeWords l s) (countWord l s).toNat).2 last hit

theorem checkedTaken (pos : 0 < (countWord l s).toNat) (hit : checkedEnd l s = some last) :
    (takenWord l s).toNat ≤ last.toNat := by
  unfold checkedEnd at hit
  cases cnt : (countWord l s).toNat with
  | zero => omega
  | succ n =>
    rw [cnt, rangesGuardEnd] at hit
    split at hit
    next accepted =>
      have bound := scanEndMonotone _ _ _ _ _ hit
      rcases ((firstRouteOK _ _ _).mp accepted).2 with z | ⟨_,fit⟩
      · rw [z]; exact Nat.zero_le _
      · exact Nat.le_trans fit bound
    next => contradiction

theorem rejectedResult (small : (countWord l s).toNat ≤ 4) (pos : 0 < (countWord l s).toNat)
    (miss : checkedEnd l s = none) : result machine l s = (2, liveByte s s.machine) := by
  have bad : valid (inputState l s) = false := by
    apply Bool.eq_false_iff.mpr
    intro good
    have ok := ((validScan small pos).mp good).1
    simp [miss] at ok
  have code : status (inputState l s) = 2 := by simp [status,bad]
  change expected (liveByte s s.machine) (key l s).space (key l s).block = _
  unfold expected
  dsimp only
  have rollback := invalidRollback (inputState l s) (by rw [code]; decide)
  unfold inputState at rollback code
  rw [rollback,code]
  rfl

end Quic.CrxCompact.RISCV64
