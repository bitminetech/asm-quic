import Expected.QuicStreamCreditReference

namespace Quic.StreamCredit

theorem maxOffset_value : maxOffset = 2^62 - 1 := by decide

theorem replenish_contract (w flag : Word) (c : Credit) (valid : validCredit c) :
    CreditContract w flag c (replenish w flag c) := by
  have bound := valid.2
  have consumed := valid.1
  generalize hp : min maxOffset (c.consumed.toNat + w.toNat) = proposed
  have capacity : proposed ≤ maxOffset := hp ▸ Nat.min_le_left ..
  have noWrap : proposed < 2^64 := by rw [maxOffset_value] at capacity; omega
  unfold CreditContract replenish
  rw [hp]
  dsimp only
  by_cases h : 2 * (c.advertised.toNat - c.consumed.toNat) ≤ w.toNat ∧ c.advertised.toNat < proposed
  · rw [if_pos h]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap]
    have different : BitVec.ofNat 64 proposed ≠ c.advertised := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap] at this
      omega
    simp [validCredit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap,
      different, h, capacity, Nat.le_of_lt h.2, show c.consumed.toNat ≤ proposed by omega]
  · rw [if_neg h]
    simp [validCredit, consumed, bound, h]

theorem reference_expected : ReferenceExpected := by
  intro w s hv
  refine ⟨rfl, ?_, ?_, replenish_contract _ _ _ hv.2.2.2⟩
  · intro h
    simpa [reference, h] using replenish_contract w.stream maxStreamData s.stream hv.2.2.1
  · intro h
    simp [reference, h]

end Quic.StreamCredit
