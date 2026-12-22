import Expected.QuicHeapAllocARM64
import Expected.QuicHeapAllocRegion
import Expected.QuicStreamAdvanceARM64
import Std.Tactic.BVDecide

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
structure MemoryFrame (allowed : Address → Prop) (m t : Memory) : Prop where
  outside : ∀ a, ¬ allowed a → t.read8 a = m.read8 a
  perm : ∀ a, t.perm a = m.perm a
  readable : ∀ a width, m.canRead a width = true → t.canRead a width = true

end Quic.StreamAdvance.ARM64
