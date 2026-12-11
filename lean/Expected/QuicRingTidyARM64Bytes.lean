import Expected.QuicRingTidyARM64Trace
import Expected.QuicRingTidyByteBridge

namespace Quic.RingTidy.ARM64

open Arm64

def ByteCorrespondenceExpected : Prop :=
  ∀ (base : Word) (s : State) (metaExtent recordExtent : Nat),
    let bytes := extractBytes s.mem.read8
    ExecutionEntry base s →
    Layout (metadata s).toNat (records s).toNat metaExtent recordExtent
      (loadWord bytes (metadata s).toNat) (loadWord bytes ((metadata s).toNat + 8))
      (loadWord bytes ((metadata s).toNat + 16)) →
    ∃ events after, Fetched (program base) events s after ∧ after.pc = reg s 30 ∧ reg after 0 = 0 ∧
      ∀ a, a < 2^64 →
        extractBytes after.mem.read8 a = memoryAfter bytes (metadata s).toNat (records s).toNat a

end Quic.RingTidy.ARM64
