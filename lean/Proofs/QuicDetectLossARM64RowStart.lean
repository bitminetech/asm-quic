import Proofs.QuicDetectLossRowData
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SampleCheck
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

structure RowScan (a : Invocation os) (s : State) (i : Nat) (item : Expected.Slot)
    (off : Nat) (q : List HistoryEntry × Option SpanSweep) (rows : List HistoryEntry) (bar : Address) : Prop
    extends Tracking a s i item off q where
  tail : TailRows a.input.x rows
  time : reg s 11 = packetTimeW a.input item
  addr : reg s 9 = rowPtr (buffers a) a.input.ring a.input.x rows
  count : reg s 10 = BitVec.ofNat 64 rows.length
  barrier : reg s 12 = bar

def rowStartTrace (p : Buffers) : List Event :=
  [⟨p.entry+404,4,[(.read,frame p+128,16)]⟩,⟨p.entry+408,4,[]⟩]

theorem rowStart_run (e : Loaded l a) (h : Tracking a s i item 404 q)
    (tail : TailRows a.input.x q.1) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (rowStartTrace (buffers a)) s t ∧ RowScan a t i item 412 q q.1 0 := by
  let p := buffers a
  let u := scalar s 101
  let t := scalar u 102
  have image := h.toControl.image e
  have rd : Grant s 101 := by
    refine ⟨spAligned_of_mod _ ?_,?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · rw [h.sp]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 128 8 (by decide) (by decide))))))
    · rw [h.sp,BitVec.add_assoc]
      exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr
        (e.geometry.stack_read (stack_room e.geometry 136 8 (by decide) (by decide))))))
  have pcu : u.pc = p.entry + 408 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 412 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨101,by decide⟩ image h.running h.pc rd
      (scalarStep (s := u) ⟨102,by decide⟩ image h.running pcu trivial (.stop t))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    have n12 : j ≠ 12#5 := fun hj => (by decide : ¬18 ≤ (12#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 9 _).write 10 _).write 12 _).read j = _
    simp [RegFile.read,RegFile.write,n9,n10,n12]

  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.atSlot,h.progress,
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
  · simpa only [rowStartTrace,observe,h.sp] using path
  · change s.mem.read64 (s.sp+128) = _
    rw [h.sp];exact h.history
  · change s.mem.read64 (s.sp+128+8) = _
    rw [h.sp,BitVec.add_assoc];exact h.remaining

end Quic.DetectLoss.Machine.ARM64
