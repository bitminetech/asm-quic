import Reference.QuicShellNow

namespace Quic.ShellNow

variable {r : Reading}

theorem splitScale (h : Valid r) :
    micros r = r.ticks.toNat / r.frequency.toNat * 1000000 +
      r.ticks.toNat % r.frequency.toNat * 1000000 / r.frequency.toNat := by
  unfold micros
  generalize r.ticks.toNat = t
  have pos := h.positive
  generalize r.frequency.toNat = f at pos ⊢
  conv => lhs;arg 1;arg 1;rw [← Nat.mod_add_div t f]
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul_div_left _ _ pos,Nat.add_comm]

theorem splitMachine (h : Valid r) :
    (r.ticks / r.frequency) * 1000000 +
      ((r.ticks - (r.ticks / r.frequency) * r.frequency) * 1000000) / r.frequency = result r := by
  have scaled := splitScale h
  have whole := Nat.mul_div_le r.ticks.toNat r.frequency.toNat
  have rest := Nat.mod_lt r.ticks.toNat h.positive
  have small : r.ticks.toNat % r.frequency.toNat * 1000000 < 2^64 := by
    have := h.frequencyBound
    omega
  have back : ((r.ticks / r.frequency) * r.frequency).toNat =
      r.frequency.toNat * (r.ticks.toNat / r.frequency.toNat) := by
    rw [BitVec.toNat_mul,BitVec.toNat_udiv,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)]
  have remainder : (r.ticks - (r.ticks / r.frequency) * r.frequency).toNat =
      r.ticks.toNat % r.frequency.toNat := by
    have le : ((r.ticks / r.frequency) * r.frequency).toNat ≤ r.ticks.toNat := by
      rw [back];exact whole
    rw [BitVec.toNat_sub_of_le le,back]
    have := Nat.div_add_mod r.ticks.toNat r.frequency.toNat
    omega
  have fit := h.duration
  rw [scaled] at fit
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_udiv,BitVec.toNat_udiv,
    BitVec.toNat_mul,remainder,result,BitVec.toNat_ofNat]
  change (r.ticks.toNat / r.frequency.toNat * 1000000 % 2^64 +
    (r.ticks.toNat % r.frequency.toNat * 1000000 % 2^64) / r.frequency.toNat) % 2^64 = _
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit),← scaled]

end Quic.ShellNow
