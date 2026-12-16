import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RowRead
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

open Quic.HeapFree.X86_64 (cmp comparison_carry)

def rowCompareTrace (p : Buffers) : List Event := [⟨addr p.entry 503,3,[]⟩,⟨addr p.entry 506,2,[]⟩]

theorem rowCompare_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : RowScan a s i item 503 q (row :: rows) bar)
    (stamp : s.regs.r11 = rowTime row) :
    ∃ t, Steps (buffers a).entry (rowCompareTrace (buffers a)) s t ∧
      RowScan a t i item (if pkt.timeSent ≤ row.timeSent then 527 else 508) q (row :: rows) bar ∧
      t.regs.r11 = rowTime row := by
  let p := buffers a
  have sent := (a.input.packetValues valid h.atSlot live).2.2
  have time := (a.input.historyData valid h.atSlot h.tail).2.1
  let u : Cpu := {cmp s .q s.regs.r11 s.regs.r8 with rip := addr p.entry 506}
  let t : Cpu := {u with rip := addr p.entry (if !u.flags.cf then 527 else 508)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (rowCompareTrace p) s t :=
    scalarStep (s := s) 503 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 503 ≠ 708) h))
      (scalarStep (s := u) 506 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 506 ≠ 708) h)) (.stop t))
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
    h.barrier⟩,stamp⟩
  have flag : u.flags.cf = decide (row.timeSent < pkt.timeSent) := by
    change (cmp s .q s.regs.r11 s.regs.r8).flags.cf = _
    rw [comparison_carry,stamp,h.time,time,sent]
  change addr p.entry (if !u.flags.cf then 527 else 508) = _
  simp only [flag,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt,p]

end Quic.DetectLoss.Machine.X86_64
