import Proofs.QuicRecordGoneSpaceLink
import Expected.QuicSpaceContract
import Proofs.QuicRecordGoneAccounting

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address)

theorem space_value (v : Address) :
    Space.Registered.result v = BitVec.ofNat 64 (RecordGone.spaceOffset v.toNat) := by
  have z : (v = 0) = (v.toNat = 0) :=
    propext ⟨fun h => h ▸ rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have o : (v = 1) = (v.toNat = 1) :=
    propext ⟨fun h => h ▸ rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [Space.Registered.result,Space.Registered.decodeIndex,RecordGone.spaceOffset,z,o]

theorem index_lt {mem : HeapAlloc.Bytes} {p : Buffers} (a : Input mem p) :
    (pnIndex mem p).toNat < 3 := by
  have h : packetSpace (info (stateBytes mem p) (request (requestBytes mem p))) < 3 :=
    a.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [pnIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact h

theorem index_eq (mem : HeapAlloc.Bytes) (p : Buffers) :
    (pnIndex mem p).toNat = packetSpace (info (stateBytes mem p) (request (requestBytes mem p))) := by
  rw [pnIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold packetSpace;omega)]

theorem index_mask (mem : HeapAlloc.Bytes) (p : Buffers) :
    (metadata (stateBytes mem p) (request (requestBytes mem p)) >>> (16 : Nat)) &&& 255 =
      pnIndex mem p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,metadata_nat,Nat.shiftRight_eq_div_pow,index_eq]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

end Quic.RecordGone.Registered
