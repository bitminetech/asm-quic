import Expected.QuicRangeRemoveX86Call

namespace Quic.RangeRemove.X86_64
open X86

def bytes (m : Mem) : ByteMemory :=
  fun addr =>
    if addr < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 addr)) else 0

def BytesExpected : Prop :=
  ∀ (s : Cpu), (s.regs.rdi).toNat + spaceSize ≤ 2^64 →
    bytes (callMemory s) =
      memoryAfter (bytes s.mem) (s.regs.rdi).toNat (count s).toNat (index s).toNat

end Quic.RangeRemove.X86_64
