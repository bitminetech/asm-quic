import Proofs.QuicDetectLossScanState
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ScanSetup
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

structure Scanning (a : Invocation os) (s : State) (i off : Nat) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  bound : i ≤ a.input.x.occupied.length
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  number : reg s 25 = largest a
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x
  latest : reg s 26 = (latestLossW a.input.x i)
  cursor : reg s 24 = (BitVec.ofNat 64 i)
  first : getLocal (buffers a) s.mem 32 = (earliestW (prefixCursor a.input.x i).2)
  last : getLocal (buffers a) s.mem 40 = (lastW (prefixCursor a.input.x i).2)
  span : getLocal (buffers a) s.mem 48 = (bestW (prefixCursor a.input.x i).2)
  history : getLocal (buffers a) s.mem 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length

theorem ScanReady.start (h : ScanReady a s) : Scanning a s 0 220 := by
  refine ⟨h.toControl,h.pc,Nat.zero_le _,start_scan (a := a.input) h.view,
    h.base,h.index,h.connPtr,h.ptr,h.number,h.delay,h.cutoff,?_,h.cursor,?_,?_,?_,?_,?_⟩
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

end Quic.DetectLoss.Machine.ARM64
