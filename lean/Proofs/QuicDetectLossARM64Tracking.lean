import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64FlagShift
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

structure Tracking (a : Invocation os) (s : State) (i : Nat) (item : Expected.Slot) (off : Nat) (q : List HistoryEntry × Option SpanSweep) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  number : reg s 25 = largest a
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x
  latest : reg s 26 = (latestLossW a.input.x (i+1))
  cursor : reg s 24 = (BitVec.ofNat 64 (i+1))
  first : getLocal (buffers a) s.mem 32 = (earliestW q.2)
  last : getLocal (buffers a) s.mem 40 = (lastW q.2)
  span : getLocal (buffers a) s.mem 48 = (bestW q.2)
  history : getLocal (buffers a) s.mem 16 = rowPtr (buffers a) a.input.ring a.input.x q.1
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 q.1.length
  record : reg s 0 = slotPtr (buffers a) item

theorem Visiting.track (h : Visiting a s i item off)
    (unchanged : latestLossW a.input.x (i+1) = latestLossW a.input.x i) :
    Tracking a s i item off (prefixCursor a.input.x i) :=
  ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.pc,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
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

theorem Tracking.flags (h : Tracking a s i item off q) (v : PState) (next : Nat) :
    Tracking a {s with pstate := v, pc := (buffers a).entry + BitVec.ofNat 64 next} i item next q :=
  ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩

end Quic.DetectLoss.Machine.ARM64
