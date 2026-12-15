import Proofs.QuicStreamAdvanceDeletion

namespace Quic.StreamAdvance.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.RangesRemove (byteAfter count slotAddress status)

theorem removeOutside {b i : Nat} (m : Bytes) (out : ¬ (b ≤ i ∧ i < b+104)) :
    byteAfter m b 0 6 i = m i := by
  by_cases h : count m b ≤ 6 ∧ 0 < count m b
  · simp only [byteAfter,RangesRemove.status,if_pos h,slotAddress,ite_true]
    repeat' first | rfl | omega | split
  · simp [byteAfter,RangesRemove.status,h]

theorem removeWithin {x y : Bytes} {b c : Nat}
    (eq : ∀ i < 104, x (b+i) = y (c+i)) {i : Nat} (bound : i < 104) :
    byteAfter x b 0 6 (b+i) = byteAfter y c 0 6 (c+i) := by
  have h : count x b = count y c := congrArg UInt8.toNat (eq 0 (by decide))
  by_cases good : count y c ≤ 6 ∧ 0 < count y c
  case neg => simp [byteAfter,h,RangesRemove.status,good,eq i bound]
  simp only [byteAfter, h, slotAddress, Nat.add_assoc, Nat.add_le_add_iff_left,
    Nat.add_lt_add_iff_left, Nat.add_eq_left, RangesRemove.status,if_pos good,ite_true]
  repeat' first | rfl | exact eq _ (by omega) | (exfalso; omega) | split

theorem removeState {m n : Bytes} {p : Buffers} {profile : Profile} {s : Nat}
    (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    (eq : n = byteAfter m (listPtr p s).toNat 0 6) :
    stateBytes n p = byteAfter (stateBytes m p) (ranges s) 0 6 := by
  funext i
  rw [eq,list_nat geo fit]
  exact shifted_result m s _ i

theorem removeFrame {m n : Bytes} {p : Buffers} {profile : Profile} {s : Nat}
    (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    (eq : n = byteAfter m (listPtr p s).toNat 0 6) (v : Address)
    (out : ¬ p.stateRegion.Contains v) : n v.toNat = m v.toNat := by
  rw [eq]
  exact removeOutside _ fun hit => out (list_contains geo fit hit)

end Quic.StreamAdvance.Registered
