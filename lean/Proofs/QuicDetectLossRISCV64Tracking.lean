import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64FlagShift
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

structure Tracking (a : Invocation) (s : RAMMachine) (i : Nat) (item : Expected.Slot) (off : Nat) (q : List HistoryEntry × Option SpanSweep) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  ptr : HasWord s 19 (spacePtr a)
  number : HasWord s 23 (largest a)
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)
  latest : HasWord s 24 (latestLossW a.input.x (i+1))
  cursor : HasWord s 22 (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) (bytes a s) 32 = (earliestW q.2)
  last : getLocal (buffers a) (bytes a s) 40 = (lastW q.2)
  span : getLocal (buffers a) (bytes a s) 48 = (bestW q.2)
  history : getLocal (buffers a) (bytes a s) 16 = rowPtr (buffers a) a.input.ring a.input.x q.1
  remaining : getLocal (buffers a) (bytes a s) 24 = BitVec.ofNat 64 q.1.length
  record : HasWord s 10 (slotPtr (buffers a) item)

theorem Visiting.track (h : Visiting a s i item off)
    (unchanged : latestLossW a.input.x (i+1) = latestLossW a.input.x i) :
    Tracking a s i item off (prefixCursor a.input.x i) :=
  ⟨⟨h.sp,h.fixed,h.saved,h.writes⟩,h.pc,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.scratch,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    by rw [unchanged];exact h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩

end Quic.DetectLoss.Machine.RISCV64
