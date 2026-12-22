import Expected.QuicCloseTimerRISCV64
import Expected.QuicV3Geometry
import Expected.QuicV3RISCV64
import Init.Data.BitVec.Bitblast

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
def blocks (a : Args) : Blocks where
  enter := [load a 0 a.bounds 8, load a 4 (a.bounds+8) 8, ev a 6]
  empty := [ev a 8, ev a 86, ev a 88]
  short := fun i => [ev a 8, ev a 12, load a 16 (a.byte i) 1, ev a 20, ev a 24, ev a 26, ev a 30, ev a 34, ev a 86, ev a 88]
  lead := fun i => [ev a 8, ev a 12, load a 16 (a.byte i) 1, ev a 20, ev a 24, ev a 26, ev a 30, ev a 34, ev a 38, ev a 40, ev a 44]
  more := fun i => [ev a 46, ev a 50, load a 54 (a.byte i) 1, ev a 58, ev a 60, ev a 64, ev a 66]
  store := fun j => [ev a 46, putWord a 68 j, ev a 70, ev a 72, ev a 74]
  finish := [putWord a 78 3, ev a 82, ev a 84]
  setupBound := by simp
  failBound := by simp
  shortBound := by intro;simp
  leadBound := by intro;simp
  moreBound := by intro;simp
  storeBound := by intro;simp
  finishBound := by simp

variable {i k j : Nat}

end Quic.V3.RVBody
