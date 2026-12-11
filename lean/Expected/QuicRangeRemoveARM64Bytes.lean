import Expected.QuicRangeRemoveARM64Call

namespace Quic.RangeRemove.ARM64
open Arm64

def bytes (m : Memory) : ByteMemory :=
  fun addr =>
    if addr < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 addr)) else 0

def BytesExpected : Prop :=
  ∀ (s : State), (s.readReg64 (.gpr 0)).toNat + spaceSize ≤ 2^64 →
    bytes (callMemory s) =
      memoryAfter (bytes s.mem) (s.readReg64 (.gpr 0)).toNat (count s).toNat (index s).toNat

end Quic.RangeRemove.ARM64
