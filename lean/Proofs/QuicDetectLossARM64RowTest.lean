import Proofs.QuicDetectLossRowValues
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RowStart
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

def rowTestTrace (p : Buffers) : List Event := [⟨p.entry+412,4,[]⟩]

theorem rowTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : RowScan a s i item 412 q rows bar) :
    ∃ t, Steps (buffers a).entry (rowTestTrace (buffers a)) s t ∧
      RowScan a t i item (if rows = [] then 452 else 416) q rows bar := by
  let p := buffers a
  have zero := a.input.rowsEmpty valid h.atSlot h.tail
  have branch : scalar s 103 =
      if rows = [] then s.setPC (s.pc+40) else s.advancePC := by
    have z : s.readReg64 (.gpr 10#5) = 0#64 ↔ rows = [] := by
      change reg s 10 = 0 ↔ _
      rw [h.count];exact zero
    change (program 0).evalInst (.cbz .W64 false (.gpr 10) 40) s = _
    simp [Program.evalInst,execInstWithSvc,State.readReg,z]
  have path : Steps p.entry (rowTestTrace p) s (scalar s 103) :=
    scalarStep (s := s) ⟨103,by decide⟩ (h.toControl.image e) h.running h.pc trivial (.stop _)
  rw [branch] at path
  by_cases empty : rows = []
  · rw [if_pos empty] at path ⊢
    have pc : (s.setPC (s.pc+40)).pc = p.entry+452 := by
      change s.pc+40 = _
      rw [h.pc,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.atSlot,h.progress,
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
    h.record⟩,
    h.tail,
    h.time,
    h.addr,
    h.count,
    h.barrier⟩⟩
  · rw [if_neg empty] at path ⊢
    have pc : s.advancePC.pc = p.entry+416 := by
      change s.pc+4 = _
      rw [h.pc,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.atSlot,h.progress,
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
    h.record⟩,
    h.tail,
    h.time,
    h.addr,
    h.count,
    h.barrier⟩⟩

end Quic.DetectLoss.Machine.ARM64
