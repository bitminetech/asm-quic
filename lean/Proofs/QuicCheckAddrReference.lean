import Reference.QuicCheckAddr

namespace Quic.CheckAddr

private theorem family_mask (family : BitVec 64) :
    family &&& 0xfffffffffffffffd#64 = 4#64 ↔ family = 4#64 ∨ family = 6#64 := by
  have mask : ~~~(2#64) = 0xfffffffffffffffd#64 := by decide +kernel
  rw [← mask]
  constructor
  · intro main
    have joined : (family &&& ~~~(2#64)) ||| (family &&& 2#64) = family := by
      rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]
    have single (i : Nat) (hi : i < 64) : (2#64).getLsbD i = decide (1 = i) := by
      change (BitVec.ofNat 64 (2^1)).getLsbD i = _
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [hi]
    by_cases present : family.getLsbD 1 = true
    · have bit : family &&& 2#64 = 2#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases atBit : i = 1
        · simp [atBit, present]
        · simp [BitVec.getLsbD_and, single i hi, Ne.symm atBit]
      rw [main, bit] at joined
      exact Or.inr joined.symm
    · have bit : family &&& 2#64 = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases atBit : i = 1
        · have absent : family.getLsbD 1 = false := Bool.eq_false_iff.mpr present
          simpa [atBit] using absent
        · simp [BitVec.getLsbD_and, single i hi, Ne.symm atBit]
      rw [main, bit] at joined
      exact Or.inl joined.symm
  · rintro (rfl | rfl) <;> decide +kernel

private theorem port_shift (port : BitVec 64) : port >>> 16 = 0#64 ↔ port < 65536#64 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.lt_def]
  change port.toNat / 65536 = 0 ↔ port.toNat < 65536
  omega

theorem metadata_mask (family port : BitVec 64) :
    ((((family &&& 0xfffffffffffffffd) ^^^ 4) ||| (port >>> 16)) = 0) ↔
      (family = 4 ∨ family = 6) ∧ port < 65536 := by
  simp [family_mask, port_shift]

theorem value_of_mask (family port : BitVec 64) :
    (if (((family &&& 0xfffffffffffffffd) ^^^ 4) ||| (port >>> 16)) = 0
      then 1 else 0) = word family port := by
  simp only [word, metadata_mask]
  simp [valid, BitVec.lt_def, ← BitVec.toNat_inj]

end Quic.CheckAddr
