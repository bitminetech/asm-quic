import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RowAck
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

def rowAdvanceTrace (p : Buffers) : List Event :=
  [⟨p.entry+440,4,[]⟩,⟨p.entry+444,4,[]⟩,⟨p.entry+448,4,[]⟩]

theorem rowAdvance_run (e : Loaded l a)
    (h : RowScan a s i item 440 q (row :: rows) bar) :
    ∃ t, Steps (buffers a).entry (rowAdvanceTrace (buffers a)) s t ∧
      RowScan a t i item 412 q rows bar := by
  let p := buffers a
  have advance := h.tail.advance p a.input.ring
  have count := rows_count_step row rows
  let u := scalar s 110
  let v := scalar u 111
  let t := scalar v 112
  have image := h.toControl.image e
  have pcu : u.pc = p.entry + 444 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 448 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry+412 := by
    change v.pc+(-36) = _
    rw [pcv,BitVec.add_assoc];rfl
  have path : Steps p.entry (rowAdvanceTrace p) s t :=
    scalarStep (s := s) ⟨110,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := u) ⟨111,by decide⟩ image h.running pcu trivial
        (scalarStep (s := v) ⟨112,by decide⟩ image h.running pcv trivial (.stop t)))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 _).write 10 _).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]

  refine ⟨t,path,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
  · change reg s 9 + 24 = _
    rw [h.addr];exact advance
  · change reg s 10 - 1 = _
    rw [h.count];exact count

end Quic.DetectLoss.Machine.ARM64
