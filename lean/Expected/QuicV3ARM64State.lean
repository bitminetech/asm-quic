import Expected.QuicHeapAllocARM64
import Expected.QuicHeapAllocRegion
import Expected.QuicSlotARM64Stages
import Expected.QuicStreamDropRxARM64
import Expected.QuicV3ARM64
import Expected.QuicV3Geometry
import Requirements.QuicRd8ARM64
import Std.Tactic.BVDecide

namespace Quic.V3.ARM64
open Arm64
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
def blocks (a : Args) : Blocks where
  enter := [load a 0 a.bounds 8, load a 4 (a.bounds+8) 8, ev a 8]
  empty := [ev a 12, ev a 16, ev a 112, ev a 116]
  short := fun i => [ev a 12, ev a 16, load a 20 (a.byte i) 1, ev a 24, ev a 28, ev a 32, ev a 36, ev a 40, ev a 44, ev a 112, ev a 116]
  lead := fun i => [ev a 12, ev a 16, load a 20 (a.byte i) 1, ev a 24, ev a 28, ev a 32, ev a 36, ev a 40, ev a 44, ev a 48, ev a 52, ev a 56]
  more := fun i => [ev a 60, ev a 64, load a 68 (a.byte i) 1, ev a 72, ev a 76, ev a 80]
  store := fun j => [ev a 60, ev a 64, putWord a 84 j, ev a 88, ev a 92, ev a 96]
  finish := [putWord a 100 3, ev a 104, ev a 108]
  setupBound := by simp
  failBound := by simp
  shortBound := by intro;simp
  leadBound := by intro;simp
  moreBound := by intro;simp
  storeBound := by intro;simp
  finishBound := by simp

variable {i k j : Nat}

end Quic.V3.ARM64
