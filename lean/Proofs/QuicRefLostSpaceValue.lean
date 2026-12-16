import Proofs.QuicRefLostSpaceLink
import Expected.QuicSpaceContract

namespace Quic.RefLost.Registered
open Quic.Baseline (Address)

theorem space_value (v : Address) :
    Space.Registered.result v = BitVec.ofNat 64 (RecordGone.spaceOffset v.toNat) := by
  have z : (v = 0) = (v.toNat = 0) :=
    propext ⟨fun h => h ▸ rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have o : (v = 1) = (v.toNat = 1) :=
    propext ⟨fun h => h ▸ rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [Space.Registered.result,Space.Registered.decodeIndex,RecordGone.spaceOffset,z,o]

end Quic.RefLost.Registered
