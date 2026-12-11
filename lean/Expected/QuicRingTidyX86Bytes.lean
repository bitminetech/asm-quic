import Expected.QuicRingTidyX86Trace
import Expected.QuicRingTidyByteBridge

namespace Quic.RingTidy.X86_64

open X86

def ByteCorrespondenceExpected : Prop :=
  ∀ (base : Val) (s : Cpu) (metaExtent recordExtent : Nat),
    let bytes := extractBytes s.mem.read
    ExecutionEntry base s →
    Layout s.regs.rdi.toNat s.regs.rsi.toNat metaExtent recordExtent
      (loadWord bytes s.regs.rdi.toNat) (loadWord bytes (s.regs.rdi.toNat + 8))
      (loadWord bytes (s.regs.rdi.toNat + 16)) →
    ∃ events after, Fetched base events s after ∧ after.rip = s.mem.readSize .q s.regs.rsp ∧
      after.regs.rax = 0 ∧ ∀ a, a < 2^64 →
        extractBytes after.mem.read a = memoryAfter bytes s.regs.rdi.toNat s.regs.rsi.toNat a

end Quic.RingTidy.X86_64
