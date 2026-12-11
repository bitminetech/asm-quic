import Expected.QuicRangesRemoveX86Call

namespace Quic.RangesRemove.X86_64
open X86

def bytes (m : Mem) : ByteMemory :=
  fun addr =>
    if addr < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 addr)) else 0

def BytesExpected : Prop :=
  ∀ (s : Cpu), (s.regs.rdi).toNat + listSize (capacity s).toNat ≤ 2^64 →
    bytes (callMemory s) =
      byteAfter (bytes s.mem) s.regs.rdi.toNat (index s).toNat (capacity s).toNat

end Quic.RangesRemove.X86_64
