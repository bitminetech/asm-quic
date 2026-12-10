import Reference.QuicCCLost

namespace Quic.CCLost

theorem noReaction (s : CongestionState) (sent now : BitVec 64)
    (inside : sent.toNat ≤ s.recovery.toNat) :
    transition s sent now = s := by
  simp [transition, newEpoch, Nat.not_lt.mpr inside]

theorem newReaction (s : CongestionState) (sent now : BitVec 64)
    (after : s.recovery.toNat < sent.toNat) :
    transition s sent now =
      ⟨now, BitVec.ofNat 64 (max 2400 (s.window.toNat / 2)), BitVec.ofNat 64 (s.window.toNat / 2)⟩ := by
  change newEpoch s sent at after
  simp [transition, after, minimumWindow]

theorem halfWord (window : BitVec 64) :
    BitVec.ofNat 64 (window.toNat / 2) = window >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  have h := window.isLt
  simp [BitVec.toNat_ushiftRight]
  omega

theorem floorWord (window : BitVec 64) :
    BitVec.ofNat 64 (max minimumWindow (window.toNat / 2)) =
      if (window >>> 1).toNat < 2400 then (2400 : BitVec 64) else window >>> 1 := by
  have half : (window >>> 1).toNat = window.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight]
    omega
  by_cases small : window.toNat / 2 < 2400
  · simp [half, small, minimumWindow, Nat.max_eq_left (Nat.le_of_lt small)]
  · simp [half, small, minimumWindow, Nat.max_eq_right (Nat.le_of_not_gt small), halfWord]

example : transition ⟨9, 2400, 2400⟩ 10 11 = ⟨11, 2400, 1200⟩ := by decide
example : transition ⟨9, 4799, 6000⟩ 10 11 = ⟨11, 2400, 2399⟩ := by decide
example : transition ⟨9, 4800, 6000⟩ 10 11 = ⟨11, 2400, 2400⟩ := by decide
example : transition ⟨9, 4803, 6000⟩ 10 11 = ⟨11, 2401, 2401⟩ := by decide
example : transition ⟨9, 6000, 3000⟩ 9 11 = ⟨9, 6000, 3000⟩ := by decide

end Quic.CCLost
