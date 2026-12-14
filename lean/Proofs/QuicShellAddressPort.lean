import Reference.QuicShellAddress

namespace Quic.ShellAddress

theorem portWord (high low : BitVec 8) :
    BitVec.ofNat 64 (port high low) = (high ++ low).zeroExtend 64 := by
  have packed : port high low = 256 * high.toNat + low.toNat := by
    simp [port, EthLib.Base.ByteOrder.ofBE_eq_foldl]
  have pack : (high ++ low).toNat = high.toNat * 256 + low.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt]
    simp [Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, pack, packed, Nat.mul_comm]

end Quic.ShellAddress
