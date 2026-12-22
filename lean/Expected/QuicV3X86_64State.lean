import Expected.QuicHeapAllocRegion
import Expected.QuicStreamDropRxX86
import Expected.QuicV3Geometry
import Expected.QuicV3X86_64
import Requirements.QuicRd8X86_64
import Std.Tactic.BVDecide

namespace Quic.V3.X86_64
open X86
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
def blocks (a : Args) : Blocks where
  enter := [load a 0 a.bounds 8, load a 3 (a.bounds+8) 8, ev a 7]
  empty := [ev a 13, ev a 16, ev a 99, load a 104 a.sp 8]
  short := fun i => [ev a 13, ev a 16, load a 18 (a.byte i) 1, ev a 23, ev a 26, ev a 29, ev a 35, ev a 38, ev a 41, ev a 44, ev a 47, ev a 99, load a 104 a.sp 8]
  lead := fun i => [ev a 13, ev a 16, load a 18 (a.byte i) 1, ev a 23, ev a 26, ev a 29, ev a 35, ev a 38, ev a 41, ev a 44, ev a 47, ev a 49, ev a 52, ev a 56]
  more := fun i => [ev a 59, ev a 62, ev a 64, load a 68 (a.byte i) 1, ev a 73, ev a 76, ev a 79]
  store := fun j => [ev a 59, ev a 62, putWord a 81 j, ev a 84, ev a 88, ev a 91]
  finish := [putWord a 93 3, ev a 96, load a 98 a.sp 8]
  setupBound := by simp
  failBound := by simp
  shortBound := by intro;simp
  leadBound := by intro;simp
  moreBound := by intro;simp
  storeBound := by intro;simp
  finishBound := by simp

variable {i k j : Nat}

end Quic.V3.X86_64
