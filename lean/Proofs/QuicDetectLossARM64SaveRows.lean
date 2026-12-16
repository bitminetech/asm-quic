import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RowSweep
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

def saveRowsTrace (p : Buffers) : List Event := [⟨p.entry+452,4,[(.write,frame p+128,16)]⟩]

theorem saveRows_run (e : Loaded l a) (h : RowScan a s i item 452 q rows bar) :
    ∃ t, Steps (buffers a).entry (saveRowsTrace (buffers a)) s t ∧
      Tracking a t i item 456 (rows,q.2) ∧ reg t 11 = packetTimeW a.input item ∧ reg t 12 = bar := by
  let p := buffers a
  let b := rowPtr p a.input.ring a.input.x rows
  let n := BitVec.ofNat 64 rows.length
  let t : State := {s with mem := (s.mem.write64 (s.sp+128) (reg s 9)).write64 (s.sp+128+8) (reg s 10),pc := s.pc+4}
  have image := h.toControl.image e
  have g := e.geometry
  have align : s.spAligned = true := by
    apply spAligned_of_mod
    rw [h.sp]
    have aligned := g.frame_align (initial_align e)
    rw [frame_base] at aligned;exact aligned
  have pair : Grant s 113 := by
    refine ⟨align,?_,?_⟩
    · change s.mem.canWrite (s.sp+128) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room g 128 8 (by decide) (by decide)))
    · change s.mem.canWrite (s.sp+128+8) 8 = true
      rw [h.sp,h.writes.writeable,BitVec.add_assoc]
      exact e.writable _ _ (.inr (stack_room g 136 8 (by decide) (by decide)))
  have path := scalarStep (s := s) ⟨113,by decide⟩ image h.running h.pc pair (.stop t)
  have mem : t.mem = putLocal p (putLocal p s.mem 16 b) 24 n := by
    change (s.mem.write64 (s.sp+128) (reg s 9)).write64 (s.sp+128+8) (reg s 10) = _
    simp only [h.sp,h.addr,h.count,b,n,putLocal,localWord,slot,p,BitVec.add_assoc]
    <;> rfl
  have pct : t.pc = p.entry + 456 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have g := e.geometry
  have saved := (h.saved.put g 16 (by decide) b).put g 24 (by decide) n
  have stack := (local_frame g s.mem 16 (by decide) b).trans (local_frame g _ 24 (by decide) n)
  rw [← mem] at saved stack
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 64) (apart : j+8 ≤ 16 ∨ 24+8 ≤ j) :
      getLocal p t.mem j = getLocal p s.mem j := by
    rw [mem,local_keep g _ 24 j (by decide) fit (by omega)]
    exact local_keep g _ 16 j (by decide) fit (by omega) _
  have low : getLocal p t.mem 16 = b := by
    rw [mem,local_keep g _ 24 16 (by decide) (by decide) (by decide),local_written g _ 16 (by decide)]
  have high : getLocal p t.mem 24 = n := by rw [mem,local_written g _ 24 (by decide)]
  refine ⟨t,?_,⟨next,pct,h.atSlot,h.progress.reframe keep,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    (safe 32 (by decide) (by decide)).trans h.first,
    (safe 40 (by decide) (by decide)).trans h.last,
    (safe 48 (by decide) (by decide)).trans h.span,
    low,
    high,
    h.record⟩,
    h.time,h.barrier⟩
  simpa only [saveRowsTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.ARM64
