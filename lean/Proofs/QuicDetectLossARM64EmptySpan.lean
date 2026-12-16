import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ReadPrevious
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

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def emptySpanTrace (p : Buffers) : List Event := [⟨p.entry+460,4,[]⟩]

theorem emptySpan_run (e : Loaded l a) (h : Tracking a s i item 460 q)
    (time : reg s 11 = packetTimeW a.input item) (ack : reg s 12 = bar) (word : reg s 9 = earliestW q.2) :
    ∃ t, Steps (buffers a).entry (emptySpanTrace (buffers a)) s t ∧
      Tracking a t i item (if earliestW q.2 = 0 then 480 else 464) q ∧
      reg t 11 = packetTimeW a.input item ∧ reg t 12 = bar ∧ reg t 9 = earliestW q.2 := by
  let p := buffers a
  have branch : scalar s 115 =
      if earliestW q.2 = 0 then s.setPC (s.pc+20) else s.advancePC := by
    change (program 0).evalInst (.cbz .W64 false (.gpr 9) 20) s = _
    have eq : s.readReg64 (.gpr 9#5) = earliestW q.2 := word
    simp [Program.evalInst,execInstWithSvc,State.readReg,eq]
  have path : Steps p.entry (emptySpanTrace p) s (scalar s 115) :=
    scalarStep (s := s) ⟨115,by decide⟩ (h.toControl.image e) h.running h.pc trivial (.stop _)
  rw [branch] at path
  by_cases check : earliestW q.2 = 0
  · rw [if_pos check] at path ⊢
    have pc : (s.setPC (s.pc+20)).pc = p.entry+480 := by
      change s.pc+20 = _
      rw [h.pc,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.atSlot,h.progress,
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
    h.record⟩,time,ack,word⟩
  · rw [if_neg check] at path ⊢
    have pc : s.advancePC.pc = p.entry+464 := by
      change s.pc+4 = _
      rw [h.pc,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.atSlot,h.progress,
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
    h.record⟩,time,ack,word⟩

end Quic.DetectLoss.Machine.ARM64
