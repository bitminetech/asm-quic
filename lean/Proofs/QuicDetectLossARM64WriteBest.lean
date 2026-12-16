import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SaveEndpoints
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

def writeBestTrace (p : Buffers) : List Event := [⟨p.entry+504,4,[(.write,frame p+160,8)]⟩]

theorem writeBest_run (e : Loaded l a) {st result : SpanSweep}
    (h : Tracking a s i item 504 (rows,some st))
    (lo : result.earliest = st.earliest) (hi : result.last = st.last)
    (value : reg s 10 = bestW (some result)) :
    ∃ t, Steps (buffers a).entry (writeBestTrace (buffers a)) s t ∧
      Tracking a t i item 508 (rows,some result) := by
  let p := buffers a
  let val := bestW (some result)
  let t : State := {s with mem := s.mem.write64 (s.sp+160) (reg s 10),pc := s.pc+4}
  have image := h.toControl.image e
  have wr : Grant s 126 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canWrite (s.sp+160) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room e.geometry 160 8 (by decide) (by decide)))
  have path := scalarStep (s := s) ⟨126,by decide⟩ image h.running h.pc wr (.stop t)
  have mem : t.mem = putLocal p s.mem 48 val := by
    change s.mem.write64 (s.sp+160) (reg s 10) = _
    rw [h.sp,value];rfl
  have pct : t.pc = p.entry + 508 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have g := e.geometry
  have saved := h.saved.put g 48 (by decide) val
  have stack := local_frame g s.mem 48 (by decide) val
  have best := local_written g s.mem 48 (by decide) val
  rw [← mem] at saved stack best
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 48) :
      getLocal p t.mem j = getLocal p s.mem j := by
    rw [mem];exact local_keep g _ 48 j (by decide) (by omega) (by omega) _
  have firstEq : earliestW (some result) = earliestW (some st) :=
    congrArg (BitVec.ofNat 64) lo
  have lastEq : lastW (some result) = lastW (some st) :=
    congrArg (BitVec.ofNat 64) hi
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
    ((safe 32 (by decide)).trans h.first).trans firstEq.symm,
    ((safe 40 (by decide)).trans h.last).trans lastEq.symm,
    best,
    (safe 16 (by decide)).trans h.history,
    (safe 24 (by decide)).trans h.remaining,
    h.record⟩⟩
  simpa only [writeBestTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.ARM64
