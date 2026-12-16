import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86WriteBest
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

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

open Quic.HeapFree.X86_64 (cmp)

def spanDiffTrace (p : Buffers) : List Event := [⟨addr p.entry 575,3,[]⟩]

def widthW (st : SpanSweep) := lastW (some st) - earliestW (some st)

theorem spanDiff_run (e : Loaded l a) (targets : Targets (buffers a)) {st : SpanSweep}
    (h : Tracking a s i item 575 (rows,some st))
    (first : s.regs.r9 = earliestW (some st)) (time : s.regs.r8 = lastW (some st)) :
    ∃ t, Steps (buffers a).entry (spanDiffTrace (buffers a)) s t ∧
      Tracking a t i item 578 (rows,some st) ∧ t.regs.r8 = widthW st := by
  let p := buffers a
  let t : Cpu := {cmp s .q s.regs.r8 s.regs.r9 with
    regs := {s.regs with r8 := s.regs.r8-s.regs.r9},rip := addr p.entry 578}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (spanDiffTrace p) s t :=
    scalarStep (s := s) 575 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 575 ≠ 708) h)) (.stop t)
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.record⟩,?_⟩
  change s.regs.r8 - s.regs.r9 = _
  rw [time,first];rfl

end Quic.DetectLoss.Machine.X86_64
