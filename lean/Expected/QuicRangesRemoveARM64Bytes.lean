import Expected.QuicRangesRemoveARM64Call

namespace Quic.RangesRemove.ARM64
open Arm64

def bytes (m : Memory) : ByteMemory :=
  fun addr =>
    if addr < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 addr)) else 0

def BytesExpected : Prop :=
  ∀ (s : State), (s.readReg64 (.gpr 0)).toNat + listSize (capacity s).toNat ≤ 2^64 →
    bytes (callMemory s) =
      byteAfter (bytes s.mem) (s.readReg64 (.gpr 0)).toNat (index s).toNat (capacity s).toNat

end Quic.RangesRemove.ARM64
