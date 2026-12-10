import Expected.QuicHpMaskARM64Call
import Expected.QuicHpMaskComposition

namespace Quic.HpMask.ARM64
open Arm64

def memoryBytes (m : Memory) : ByteModel := fun a => UInt8.ofBitVec (m.read8 a)

def CopyBlockExpected : Prop :=
  ∀ s, copyReady s → s.readReg64 .x0 = 0#64 →
    readBlock (memoryBytes (commitMask s).mem) (s.readReg64 (.gpr 20)) =
      readBlock (memoryBytes s.mem) (s.sp + 64#64)

end Quic.HpMask.ARM64
