import Reference.QuicVlen

namespace Quic.Vlen

theorem width_cases (value : UInt64) (bound : value.toNat < 2 ^ 62) :
    width value bound = if value.toNat < 64 then 1 else
      if value.toNat < 16384 then 2 else
        if value.toNat < 1073741824 then 4 else 8 := by
  unfold width EthLib.Networking.Quic.Varint.minWidth
  split <;> simp_all [EthLib.Networking.Quic.Varint.tailLength]
  split <;> simp_all [EthLib.Networking.Quic.Varint.tailLength]
  split <;> simp_all [EthLib.Networking.Quic.Varint.tailLength] <;> decide

#print axioms width_cases
end Quic.Vlen
