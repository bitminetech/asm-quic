import Expected.QuicRangeInsertARM64Call

namespace Quic.RangeInsert.ARM64
open Arm64

def bytes (m : Memory) : ByteMemory :=
  fun addr => if addr < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 addr)) else 0

def BytesExpected : Prop :=
  ∀ (s : State), (w s 0).toNat + spaceSize ≤ 2^64 →
    bytes (callMemory s) =
      memoryAfter (bytes s.mem) (w s 0).toNat (entryCount s).toNat (entryIndex s).toNat
        (UInt64.ofBitVec (entryPN s))

end Quic.RangeInsert.ARM64
