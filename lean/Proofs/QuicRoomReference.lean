import Reference.QuicRoom

namespace Quic.Room

theorem available_le (size count reserve : Nat) :
    available size count reserve ≤ size := by
  unfold available
  omega

theorem machine_subtractions (size count reserve : BitVec 64)
    (header : 24 ≤ size.toNat) (used : count.toNat ≤ size.toNat - 24) :
    let left := size - 24#64 - count
    (if left.toNat < reserve.toNat then 0 else left - reserve) =
      word size count reserve := by
  dsimp only
  have first : (24#64) ≤ size := by exact header
  have afterHeader : (size - 24#64).toNat = size.toNat - 24 :=
    BitVec.toNat_sub_of_le first
  have second : count ≤ size - 24#64 := by
    change count.toNat ≤ (size - 24#64).toNat
    rw [afterHeader]
    exact used
  have remaining := BitVec.toNat_sub_of_le second
  rw [afterHeader] at remaining
  unfold word
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (available_le _ _ _) size.isLt)]
  split
  · rename_i h
    rw [remaining] at h
    change 0 = available size.toNat count.toNat reserve.toNat
    unfold available
    omega
  · rename_i h
    have third : reserve ≤ size - 24#64 - count := by exact Nat.le_of_not_gt h
    rw [BitVec.toNat_sub_of_le third, remaining]
    rfl

end Quic.Room
