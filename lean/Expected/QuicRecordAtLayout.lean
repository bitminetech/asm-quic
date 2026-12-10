import Reference.QuicRecordAt
import EthLib.Base.ByteOrder

namespace Quic.RecordAt

/-- A readable connection and position describe an existing ring slot or a
    reserved append slot. The full ring fits within an addressable state. -/
structure RingLayout (base head capacity index : BitVec 64) : Prop where
  boundedCapacity : capacity.toNat ≤ 131071
  headInRange : head.toNat < capacity.toNat
  indexInRange : index.toNat < capacity.toNat
  baseAligned : base.toNat % 8 = 0
  ringFits : base.toNat + capacity.toNat * 128 ≤ 2 ^ 64

def offsetBytes (base head capacity index : BitVec 64) : Vector UInt8 8 :=
  EthLib.Base.ByteOrder.toLE 8
    (offset (.ofBitVec base) (.ofBitVec head) (.ofBitVec capacity) (.ofBitVec index)).toNat

end Quic.RecordAt
