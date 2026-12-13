import Proofs.QuicCrxCompactX86Validation
import Proofs.QuicCrxCompactX86Tail

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

private theorem wordZero (v : Word) : v.toNat = 0 ↔ v = 0#64 :=
  ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩

private theorem scanLastMono (base : Word) (m : Bytes) (n : Nat) (p hi : Word)
    (good : (scanPlan base m n p hi).valid = true) :
    hi.toNat ≤ (scanPlan base m n p hi).last.toNat := by
  induction n generalizing p hi with
  | zero => simp [scanPlan]
  | succ n ih =>
    let q := offset p 16
    let lo := word m q
    let next := word m (offset q 8)
    change (if decide (hi.toNat < lo.toNat) && decide (lo.toNat < next.toNat)
      then ⟨_, (scanPlan base m n q next).last, (scanPlan base m n q next).valid⟩
      else ⟨_, _, false⟩ : ScanResult).valid = true at good
    by_cases gap : hi.toNat < lo.toNat <;> by_cases width : lo.toNat < next.toNat
    all_goals simp [gap, width] at good
    have mono := ih q next good
    unfold scanPlan
    change hi.toNat ≤ (if decide (hi.toNat < lo.toNat) && decide (lo.toNat < next.toNat)
      then ⟨_, (scanPlan base m n q next).last, (scanPlan base m n q next).valid⟩
      else ⟨_, _, false⟩ : ScanResult).last.toNat
    simp only [gap, width, decide_true, Bool.and_self, if_true]
    omega

def validationSite (raw : Quic.Reference.CrxCompact.State) : Nat :=
  if status raw = 2 then 324 else if status raw = 1 then 318
  else if raw.taken = 0 then 330 else 175

theorem validationReference (base space block : Word) (m : Bytes) (n : Nat)
    (count : (word m (offset space countOffset)).toNat = n) (small : n ≤ 4) :
    let raw := Quic.CrxCompact.decode m space block
    let origin := word m (offset space baseOffset)
    let take := word m (offset space takenOffset)
    match scanEnd base space take m n with
    | none => validationSite raw = 324
    | some last => tailSite origin take last = validationSite raw ∧ last.toNat = endOf raw.ranges := by
  let raw := Quic.CrxCompact.decode m space block
  let origin := word m (offset space baseOffset)
  let take := word m (offset space takenOffset)
  let p := slotAt space 0
  let lo := word m p
  let hi := word m (offset p 8)
  let rs := rangeSeries m p n
  have decoded := decodeRanges m space block n count small
  change raw.ranges = rs at decoded
  have rawBase : raw.base = origin.toNat := rfl
  have rawTaken : raw.taken = take.toNat := rfl
  change match scanEnd base space take m n with
  | none => validationSite raw = 324
  | some last => tailSite origin take last = validationSite raw ∧ last.toNat = endOf raw.ranges
  cases hn : n with
  | zero =>
    have empty : raw.ranges = [] := decoded.trans (by simp [rs, hn, rangeSeries])
    simp only [hn, scanEnd, if_pos rfl]
    refine ⟨?_, by simp [empty, endOf]⟩
    by_cases z : take = 0#64 <;> by_cases o : origin.toNat ≤ maxCryptoOffset <;>
      simp [tailSite, validationSite, status, valid, contiguousPrefix, empty, rawBase, rawTaken,
        endOf, separated, capacity, wordZero, z, o, Nat.lt_of_not_ge, Nat.not_lt.mpr]
  | succ k =>
    let plan := scanPlan base m k p hi
    have exactPlan := scanPlanReference base m k p lo hi
    have view : raw.ranges = (⟨lo.toNat, hi.toNat⟩ : Range) :: rangeSeries m (offset p 16) k := by
      rw [decoded]
      simp only [rs, hn, rangeSeries, rangeView, lo, hi]
    have width : raw.ranges.length ≤ 4 := by
      rw [decoded]
      unfold rs
      rw [rangeSeriesMap]
      simpa [rs] using small
    have planGood : plan.valid = (separated raw.ranges &&
        (rangeSeries m (offset p 16) k).all (fun r => r.start < r.stop)) := by
      rw [view]
      exact exactPlan.1
    have prefixOK : contiguousPrefix raw = true ↔
        take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat) := by
      simp [contiguousPrefix, rawTaken, view, wordZero]
    have isValid : valid raw = true ↔ lo.toNat < hi.toNat ∧
        (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧ plan.valid = true ∧
        raw.base + endOf raw.ranges ≤ maxCryptoOffset := by
      unfold valid
      rw [planGood]
      simp only [Bool.and_eq_true, width, decide_true, true_and, decide_eq_true_eq, prefixOK]
      rw [show raw.ranges.all (fun r => r.start < r.stop) =
          (decide (lo.toNat < hi.toNat) &&
            (rangeSeries m (offset p 16) k).all (fun r => r.start < r.stop)) by rw [view]; rfl]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
        exact ⟨a, d, ⟨c, b⟩, e⟩
      · rintro ⟨a, d, ⟨c, b⟩, e⟩
        exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
    simp only [hn, scanEnd, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    change match (if lo.toNat < hi.toNat ∧
      (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧ plan.valid = true
      then some plan.last else none) with
    | none => validationSite raw = 324
    | some last => tailSite origin take last = validationSite raw ∧ last.toNat = endOf raw.ranges
    by_cases ok : lo.toNat < hi.toNat ∧
        (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧ plan.valid = true
    · rw [if_pos ok]
      have stopEq : plan.last.toNat = endOf raw.ranges := by
        rw [view]
        exact exactPlan.2 ok.2.2
      refine ⟨?_, stopEq⟩
      have keep : take.toNat ≤ plan.last.toNat := by
        have mono := scanLastMono base m k p hi ok.2.2
        rcases ok.2.1 with z | h
        · simp [z]
        · exact Nat.le_trans h.2 mono
      have validExactly : valid raw = decide (origin.toNat + plan.last.toNat ≤ maxCryptoOffset) := by
        apply Bool.eq_iff_iff.mpr
        simpa [isValid, rawBase, stopEq, ok.1, ok.2.1, ok.2.2]
      rw [validationSite, status, validExactly, ← stopEq, rawTaken]
      by_cases route : origin.toNat + plan.last.toNat ≤ maxCryptoOffset <;>
        by_cases cap : capacity < plan.last.toNat <;>
        simp [tailSite, keep, route, cap, Nat.lt_of_not_ge, Nat.not_lt.mpr, wordZero]
    · rw [if_neg ok]
      have invalid : valid raw = false := Bool.eq_false_iff.mpr fun h =>
        ok ⟨(isValid.mp h).1, (isValid.mp h).2.1, (isValid.mp h).2.2.1⟩
      simp [validationSite, status, invalid]

end Quic.CrxCompact.X86_64
