import Proofs.QuicDetectLossSpanWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SaveRows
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

def readEarliestTrace (p : Buffers) : List Event := [⟨p.entry+456,4,[(.read,frame p+144,8)]⟩]

theorem readEarliest_run (e : Loaded l a) (h : Tracking a s i item 456 q)
    (time : reg s 11 = packetTimeW a.input item) (ack : reg s 12 = bar) :
    ∃ t, Steps (buffers a).entry (readEarliestTrace (buffers a)) s t ∧
      Tracking a t i item 460 q ∧ reg t 11 = packetTimeW a.input item ∧
      reg t 12 = bar ∧ reg t 9 = earliestW q.2 := by
  let p := buffers a
  let t := scalar s 114
  have image := h.toControl.image e
  have grant : Grant s 114 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canRead (s.sp+144) 8 = true
      rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 144 8 (by decide) (by decide))))))
  have pct : t.pc = p.entry + 460 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]

  have path := scalarStep (s := s) ⟨114,by decide⟩ image h.running h.pc grant (.stop t)
  refine ⟨t,?_,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
  · change s.mem.read64 (s.sp+144) = _
    rw [h.sp];exact h.first

end Quic.DetectLoss.Machine.ARM64
