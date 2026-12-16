import Proofs.QuicDetectLossScanState
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ScanSetup
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

structure Scanning (a : Invocation) (s : RAMMachine) (i off : Nat) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  bound : i ≤ a.input.x.occupied.length
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  ptr : HasWord s 19 (spacePtr a)
  number : HasWord s 23 (largest a)
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)
  latest : HasWord s 24 (latestLossW a.input.x i)
  cursor : HasWord s 22 (BitVec.ofNat 64 i)
  first : getLocal (buffers a) (bytes a s) 32 = (earliestW (prefixCursor a.input.x i).2)
  last : getLocal (buffers a) (bytes a s) 40 = (lastW (prefixCursor a.input.x i).2)
  span : getLocal (buffers a) (bytes a s) 48 = (bestW (prefixCursor a.input.x i).2)
  history : getLocal (buffers a) (bytes a s) 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length

theorem ScanReady.start (h : ScanReady a s) : Scanning a s 0 196 := by
  refine ⟨h.toControl,h.pc,Nat.zero_le _,start_scan (a := a.input) h.view,
    h.base,h.index,h.connPtr,h.scratch,h.ptr,h.number,h.delay,h.cutoff,?_,h.cursor,?_,?_,?_,?_,?_⟩
  · rw [latestLoss_start];exact h.latest
  · rw [(prefix_zero a.input.x).2];exact h.seeds.first
  · rw [(prefix_zero a.input.x).2];exact h.seeds.last
  · rw [(prefix_zero a.input.x).2];exact h.seeds.span
  · rw [(prefix_zero a.input.x).2];exact h.history.trans (rowPtr_start _ _ _).symm
  · rw [(prefix_zero a.input.x).2];exact h.remaining

variable {i off : Nat}

theorem Scanning.count (h : Scanning a s i off) (valid : a.input.x.space ≤ 2) :
    (RangesAdd.readWord (arena a s) (a.input.c+2216)).toNat = a.input.x.occupied.length :=
  (Progress.stable (a := a.input) h.progress valid).count valid

end Quic.DetectLoss.Machine.RISCV64
