import Proofs.QuicDetectLossRowData
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SampleCheck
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

open Quic.HeapFree.X86_64 (logic)

structure RowScan (a : Invocation os) (s : Cpu) (i : Nat) (item : Expected.Slot)
    (off : Nat) (q : List HistoryEntry × Option SpanSweep) (rows : List HistoryEntry) (bar : Address) : Prop
    extends Tracking a s i item off q where
  tail : TailRows a.input.x rows
  time : s.regs.r8 = packetTimeW a.input item
  addr : s.regs.r9 = rowPtr (buffers a) a.input.ring a.input.x rows
  count : s.regs.r10 = BitVec.ofNat 64 rows.length
  barrier : s.regs.rdx = bar

def rowStartTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 482,5,[(.read,frame p+64,8)]⟩,⟨addr p.entry 487,5,[(.read,frame p+72,8)]⟩,
   ⟨addr p.entry 492,2,[]⟩]

theorem rowStart_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tracking a s i item 482 q)
    (tail : TailRows a.input.x q.1) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (rowStartTrace (buffers a)) s t ∧ RowScan a t i item 494 q q.1 0 := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsp+64)},rip := addr p.entry 487}
  let v : Cpu := {u with regs := {u.regs with r10 := s.mem.readSize .q (s.regs.rsp+72)},rip := addr p.entry 492}
  let t : Cpu := {logic v .d 0 with regs := {v.regs with rdx := 0},rip := addr p.entry 494}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 482 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 482 ≠ 708) h))
      (scalarStep (s := u) 487 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 487 ≠ 708) h))
        (scalarStep (s := v) 492 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 492 ≠ 708) h)) (.stop t)))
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
    tail,
    time,
    ?_,
    ?_,
    rfl⟩⟩
  · simpa only [rowStartTrace,observe,h.sp,show u.regs.rsp = frame p from h.sp] using path
  · change s.mem.readSize .q (s.regs.rsp+64) = _
    rw [h.sp];exact h.history
  · change s.mem.readSize .q (s.regs.rsp+72) = _
    rw [h.sp];exact h.remaining

end Quic.DetectLoss.Machine.X86_64
