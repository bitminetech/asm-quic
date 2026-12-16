import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RowRead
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

open Quic.RangesRemove.ARM64 (compareFlags)

def rowCompareTrace (p : Buffers) : List Event := [⟨p.entry+420,4,[]⟩,⟨p.entry+424,4,[]⟩]

theorem rowCompare_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : RowScan a s i item 420 q (row :: rows) bar)
    (stamp : reg s 13 = rowTime row) :
    ∃ t, Steps (buffers a).entry (rowCompareTrace (buffers a)) s t ∧
      RowScan a t i item (if pkt.timeSent ≤ row.timeSent then 452 else 428) q (row :: rows) bar ∧
      reg t 13 = rowTime row := by
  let p := buffers a
  have sent := (a.input.packetValues valid h.atSlot live).2.2
  have time := (a.input.historyData valid h.atSlot h.tail).2.1
  let u := (s.setPState (compareFlags (reg s 13) (reg s 11))).advancePC
  have cmp : scalar s 105 = u := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 11) .LSL 0) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 424 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have image := h.toControl.image e
  have path : Steps p.entry (rowCompareTrace p) s (scalar u 106) := by
    apply scalarStep (s := s) ⟨105,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 106 (scalar s 105)] (scalar s 105) _
    rw [cmp]
    exact scalarStep (s := u) ⟨106,by decide⟩ image h.running pcu trivial (.stop _)
  have branch : scalar u 106 =
      if pkt.timeSent ≤ row.timeSent then u.setPC (u.pc+28) else u.advancePC := by
    have flag : u.pstate.c = decide (pkt.timeSent ≤ row.timeSent) := by
      change (AddWithCarry64 (reg s 13) (~~~(reg s 11)) true).2.c = _
      rw [comparisonCarry,stamp,h.time,time,sent]
    change (program 0).evalInst (.bCond .CS 28) u = _
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag]
  rw [branch] at path
  by_cases later : pkt.timeSent ≤ row.timeSent
  · rw [if_pos later] at path ⊢
    have pc : (u.setPC (u.pc+28)).pc = p.entry+452 := by
      change u.pc+28 = _
      rw [pcu,BitVec.add_assoc];rfl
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
    h.barrier⟩,stamp⟩
  · rw [if_neg later] at path ⊢
    have pc : u.advancePC.pc = p.entry+428 := by
      change u.pc+4 = _
      rw [pcu,BitVec.add_assoc];rfl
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
    h.barrier⟩,stamp⟩

end Quic.DetectLoss.Machine.ARM64
