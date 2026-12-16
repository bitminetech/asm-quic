import Proofs.QuicDetectLossRowValues
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RowStart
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

open Quic.HeapFree.X86_64 (logic flag_zero)

def rowTestTrace (p : Buffers) : List Event := [⟨addr p.entry 494,3,[]⟩,⟨addr p.entry 497,2,[]⟩]

theorem rowTest_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    (h : RowScan a s i item 494 q rows bar) :
    ∃ t, Steps (buffers a).entry (rowTestTrace (buffers a)) s t ∧
      RowScan a t i item (if rows = [] then 527 else 499) q rows bar := by
  let p := buffers a
  have zero := a.input.rowsEmpty valid h.atSlot h.tail
  let u : Cpu := {logic s .q s.regs.r10 with rip := addr p.entry 497}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.zf then 527 else 499)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (rowTestTrace p) s t :=
    scalarStep (s := s) 494 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 494 ≠ 708) h))
      (scalarStep (s := u) 497 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 497 ≠ 708) h)) (.stop t))
  refine ⟨t,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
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
  change addr p.entry (if (logic s .q s.regs.r10).flags.zf then 527 else 499) = _
  simp only [flag_zero,h.count,decide_eq_true_eq,zero,p]

end Quic.DetectLoss.Machine.X86_64
