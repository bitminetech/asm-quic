import Expected.QuicHeapAllocRegion
import Expected.QuicHeapAllocX86
import Expected.QuicStreamAdvanceX86
import Std.Tactic.BVDecide

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
def MemoryFrame (allowed : Address → Prop) (m t : Mem) : Prop :=
  ∀ a, ¬ allowed a → t.read a = m.read a

end Quic.StreamAdvance.X86_64
