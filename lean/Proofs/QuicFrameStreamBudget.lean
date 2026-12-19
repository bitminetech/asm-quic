import Proofs.QuicFrameStreamScope
import Proofs.QuicFrameStreamSelectors

namespace Quic.FrameStream.Registered

def Small (ts : List Nat) := ∀ w ∈ ts, w ≤ 8

theorem smallWidths (n : Nat) (xs : List UInt8) : Small (widths n xs) := by
  induction n generalizing xs with
  | zero => simp [Small,widths]
  | succ n ih =>
    cases xs with
    | nil => simp [Small,widths]
    | cons x xs =>
      intro w hw
      rw [widths] at hw
      rcases List.mem_cons.mp hw with rfl|h
      · have hi : x.toNat < 256 := x.toBitVec.isLt
        have four : x.toNat/64 = 0 ∨ x.toNat/64 = 1 ∨ x.toNat/64 = 2 ∨ x.toNat/64 = 3 := by omega
        rcases four with h|h|h|h <;> rw [h] <;> decide
      · exact ih _ _ h

theorem Small.head {ts : List Nat} (h : Small ts) : ts.headD 0 ≤ 8 := by
  cases ts with
  | nil => decide
  | cons w ws => exact h w List.mem_cons_self

theorem Small.next {ts : List Nat} (h : Small ts) (b : Bool) : Small (nextTags b ts) := by
  unfold nextTags
  split
  · cases ts with
    | nil => exact h
    | cons w ws => exact fun k hk => h k (List.mem_cons_of_mem _ hk)
  · exact h

end Quic.FrameStream.Registered
