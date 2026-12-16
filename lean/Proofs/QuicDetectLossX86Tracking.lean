import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86FlagShift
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

structure Tracking (a : Invocation os) (s : Cpu) (i : Nat) (item : Expected.Slot) (off : Nat) (q : List HistoryEntry × Option SpanSweep) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry off
  atSlot : a.input.x.occupied[i]? = some item
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a
  delay : s.regs.r13 = delayW a.input.x
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = (latestLossW a.input.x (i+1))
  cursor : s.mem.readSize .q (slot (buffers a) 8) = (BitVec.ofNat 64 (i+1))
  first : s.mem.readSize .q (slot (buffers a) 80) = (earliestW q.2)
  last : s.mem.readSize .q (slot (buffers a) 88) = (lastW q.2)
  span : s.mem.readSize .q (slot (buffers a) 96) = (bestW q.2)
  history : s.mem.readSize .q (slot (buffers a) 64) = rowPtr (buffers a) a.input.ring a.input.x q.1
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 q.1.length
  record : s.regs.rax = slotPtr (buffers a) item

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

end Quic.DetectLoss.Machine.X86_64
