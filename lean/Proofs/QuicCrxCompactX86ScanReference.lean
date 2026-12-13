import Proofs.QuicCrxCompactX86ScanLoop

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def rangeView (m : Bytes) (p : Word) : Range :=
  ⟨(word m p).toNat, (word m (offset p 8)).toNat⟩

def rangeSeries (m : Bytes) (p : Word) : Nat → List Range
  | 0 => []
  | n+1 => rangeView m p :: rangeSeries m (offset p 16) n

theorem rangeSeriesMap (m : Bytes) (p : Word) (n : Nat) :
    rangeSeries m p n = (List.range n).map (fun j => rangeView m (offset p (16*j))) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [rangeSeries, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_apply,
      Nat.mul_zero, offsetZero]
    rw [ih]
    apply congrArg (rangeView m p :: ·)
    apply List.map_congr_left
    intro j _
    rw [offsetAdd]
    congr 2
    omega

theorem decodeRanges (m : Bytes) (space block : Word) (count : Nat)
    (hc : (word m (offset space countOffset)).toNat = count) (bound : count ≤ 4) :
    (Quic.CrxCompact.decode m space block).ranges = rangeSeries m (slotAt space 0) count := by
  rw [rangeSeriesMap]
  simp only [Quic.CrxCompact.decode, hc, Nat.min_eq_right (by omega : count ≤ 5)]
  apply List.map_congr_left
  intro i mem
  have hi := List.mem_range.mp mem
  have leg : i < 4 := by omega
  have start : offset (slotAt space 0) (16*i) = slotAt space i := by
    simp [slotAt, offsetAdd]
  simp [rangeView, rangeAt, leg, start, slotAt, offsetAdd]

theorem scanPlanReference (base : Word) (m : Bytes) (count : Nat) (p prevLo prevHi : Word) :
    let plan := scanPlan base m count p prevHi
    let ranges := (⟨prevLo.toNat, prevHi.toNat⟩ : Range) :: rangeSeries m (offset p 16) count
    let good := separated ranges && (rangeSeries m (offset p 16) count).all (fun r => r.start < r.stop)
    plan.valid = good ∧ (plan.valid = true → plan.last.toNat = endOf ranges) := by
  induction count generalizing p prevLo prevHi with
  | zero => simp [scanPlan, rangeSeries, separated, endOf]
  | succ n ih =>
    let next := offset p 16
    let lo := word m next
    let hi := word m (offset next 8)
    have child := ih next lo hi
    dsimp only at child
    dsimp only
    rw [scanPlan, rangeSeries]
    by_cases gap : prevHi.toNat < lo.toNat <;>
      by_cases width : lo.toNat < hi.toNat <;>
      simp [rangeSeries, rangeView, separated, scanPlan, gap, width, next, lo, hi, child.1, endOf,
        List.all_cons, Bool.and_assoc, Bool.and_left_comm] at * <;>
      exact child

end Quic.CrxCompact.X86_64
