import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RowTest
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

def rowReadTrace (p : Buffers) (b : Address) : List Event := [⟨addr p.entry 499,4,[(.read,b+8,8)]⟩]

theorem rowRead_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (h : RowScan a s i item 499 q (row :: rows) bar) :
    ∃ t, Steps (buffers a).entry (rowReadTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) s t ∧
      RowScan a t i item 503 q (row :: rows) bar ∧ t.regs.r11 = rowTime row := by
  let p := buffers a
  let b := rowPtr (buffers a) a.input.ring a.input.x (row :: rows)
  have f : Field p (b+8) (rowOffset a.input.ring a.input.x (row :: rows)+8) :=
    a.input.rowField valid h.atSlot h.tail 8 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).rowWord valid store h.atSlot h.tail 8 (by decide)
  have val := ((prior_word (s := s) same e f).trans stable).trans
    (a.input.historyData valid h.atSlot h.tail).1
  let t : Cpu := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.r9+8)},rip := addr p.entry 503}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 499 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 499 ≠ 708) h)) (.stop t)
  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.barrier⟩,?_⟩
  · simpa only [rowReadTrace,observe,h.addr] using path
  · change s.mem.readSize .q (s.regs.r9+8) = _
    rw [h.addr];exact val

end Quic.DetectLoss.Machine.X86_64
