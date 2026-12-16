import Proofs.QuicDetectLossScanState
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ScanSetup
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

structure Scanning (a : Invocation os) (s : Cpu) (i off : Nat) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  bound : i ≤ a.input.x.occupied.length
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a
  delay : s.regs.r13 = delayW a.input.x
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = (latestLossW a.input.x i)
  cursor : s.mem.readSize .q (slot (buffers a) 8) = (BitVec.ofNat 64 i)
  first : s.mem.readSize .q (slot (buffers a) 80) = (earliestW (prefixCursor a.input.x i).2)
  last : s.mem.readSize .q (slot (buffers a) 88) = (lastW (prefixCursor a.input.x i).2)
  span : s.mem.readSize .q (slot (buffers a) 96) = (bestW (prefixCursor a.input.x i).2)
  history : s.mem.readSize .q (slot (buffers a) 64) = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length

theorem ScanReady.start (h : ScanReady a s) : Scanning a s 0 291 := by
  refine ⟨h.toControl,h.pc,Nat.zero_le _,start_scan (a := a.input) h.view,
    h.base,h.index,h.connPtr,h.ptr,h.number,h.delay,h.cutoff,?_,h.cursor,?_,?_,?_,?_,?_⟩
  · rw [latestLoss_start];exact h.latest
  · rw [(prefix_zero a.input.x).2];exact h.first
  · rw [(prefix_zero a.input.x).2];exact h.last
  · rw [(prefix_zero a.input.x).2];exact h.span
  · rw [(prefix_zero a.input.x).2];exact h.history.trans (rowPtr_start _ _ _).symm
  · rw [(prefix_zero a.input.x).2];exact h.remaining

variable {i off : Nat}

theorem Scanning.count (h : Scanning a s i off) (valid : a.input.x.space ≤ 2) :
    (RangesAdd.readWord (arena a s) (a.input.c+2216)).toNat = a.input.x.occupied.length :=
  (Progress.stable (a := a.input) h.progress valid).count valid

end Quic.DetectLoss.Machine.X86_64
