import Expected.QuicRxLimitsReference

namespace Quic.RxLimits

theorem reference_expected : ReferenceExpected := by
  constructor
  · intro s r rejected
    unfold reference at *
    dsimp only at *
    split <;> rename_i h₁
    · rfl
    · split <;> rename_i h₂
      · rfl
      · split <;> rename_i h₃
        · rfl
        · exact False.elim (rejected (by simp only [if_neg h₁, if_neg h₂, if_neg h₃]))
  · intro s r accepted
    unfold reference at *
    dsimp only at *
    split at accepted <;> rename_i boundEnd
    · cases accepted
    · split at accepted <;> rename_i finalOk
      · cases accepted
      · split at accepted
        · cases accepted
        · rename_i credit
          have sr := s.streamSeen.isLt
          have co := s.connectionSeen.isLt
          have cm := s.connectionMax.isLt
          have er := r.endOffset.isLt
          have bound :
              s.connectionSeen.toNat + (max r.endOffset.toNat s.streamSeen.toNat -
                s.streamSeen.toNat) < 2 ^ 64 := by omega
          simp only [if_neg boundEnd, if_neg finalOk, if_neg credit, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt bound,
            Nat.mod_eq_of_lt (show max r.endOffset.toNat s.streamSeen.toNat < 2 ^ 64 by omega), and_self]

end Quic.RxLimits
