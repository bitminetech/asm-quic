import Expected.QuicHpMaskX86_64Replay
import Expected.QuicHpMaskComposition

namespace Quic.HpMask.X86_64
open X86

def memoryBytes (m : Mem) : ByteModel := fun a => UInt8.ofBitVec (m.read a)

def ByteCopyExpected : Prop :=
  ∀ s, s.ms = none → canonical (s.rip + 23#64) = true → s.regs.rax = 0#64 →
    readBlock (memoryBytes (commitMask s).mem) s.regs.rbp =
      readBlock (memoryBytes s.mem) (s.regs.rsp + 96#64)

end Quic.HpMask.X86_64
