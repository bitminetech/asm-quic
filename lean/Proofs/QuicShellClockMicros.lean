import Reference.QuicShellTime

namespace Quic.ShellTime.Clock

theorem microsCalc (x : BitVec 64) (n : Fin 1000000000) :
    x * 1000000 + BitVec.ofNat 64 n.val / 1000 =
      BitVec.ofNat 64 (x.toNat * 1000000 + n.val / 1000) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have eq : BitVec.ofNat 64 n.val / 1000 = BitVec.ofNat 64 (n.val / 1000) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    change n.val % 2^64 / 1000 = n.val / 1000 % 2^64
    omega
  rw [eq];rfl

end Quic.ShellTime.Clock
