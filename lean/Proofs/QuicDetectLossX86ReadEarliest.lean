import Proofs.QuicDetectLossSpanWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SaveRows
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

def readEarliestTrace (p : Buffers) : List Event := [⟨addr p.entry 537,5,[(.read,frame p+80,8)]⟩]

theorem readEarliest_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tracking a s i item 537 q)
    (time : s.regs.r8 = packetTimeW a.input item) (ack : s.regs.rdx = bar) :
    ∃ t, Steps (buffers a).entry (readEarliestTrace (buffers a)) s t ∧
      Tracking a t i item 542 q ∧ t.regs.r8 = packetTimeW a.input item ∧
      t.regs.rdx = bar ∧ t.regs.r9 = earliestW q.2 := by
  let p := buffers a
  let t : Cpu := {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsp+80)},rip := addr p.entry 542}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 537 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 537 ≠ 708) h)) (.stop t)
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.record⟩,time,ack,?_⟩
  · simpa only [readEarliestTrace,observe,h.sp] using path
  · change s.mem.readSize .q (s.regs.rsp+80) = _
    rw [h.sp];exact h.first

end Quic.DetectLoss.Machine.X86_64
