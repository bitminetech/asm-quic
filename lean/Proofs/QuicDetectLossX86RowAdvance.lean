import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RowAck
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

open Quic.HeapFree.X86_64 (sum)

def rowAdvanceTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 518,4,[]⟩,⟨addr p.entry 522,3,[]⟩,⟨addr p.entry 525,2,[]⟩]

theorem rowAdvance_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : RowScan a s i item 518 q (row :: rows) bar) :
    ∃ t, Steps (buffers a).entry (rowAdvanceTrace (buffers a)) s t ∧
      RowScan a t i item 494 q rows bar := by
  let p := buffers a
  have advance := h.tail.advance p a.input.ring
  have count := rows_count_step row rows
  let u : Cpu := {sum s s.regs.r9 24 with regs := {s.regs with r9 := s.regs.r9+24},rip := addr p.entry 522}
  let v : Cpu := {u with regs := {u.regs with r10 := u.regs.r10-1},
                         flags := Flags.dec .q u.regs.r10 u.flags,rip := addr p.entry 525}
  let t : Cpu := {v with rip := addr p.entry 494}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (rowAdvanceTrace p) s t :=
    scalarStep (s := s) 518 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 518 ≠ 708) h))
      (scalarStep (s := u) 522 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 522 ≠ 708) h))
        (scalarStep (s := v) 525 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 525 ≠ 708) h)) (.stop t)))
  refine ⟨t,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.tail.tail,
    h.time,
    ?_,
    ?_,
    h.barrier⟩⟩
  · change s.regs.r9+24 = _
    rw [h.addr];exact advance
  · change s.regs.r10-1 = _
    rw [h.count];exact count

end Quic.DetectLoss.Machine.X86_64
