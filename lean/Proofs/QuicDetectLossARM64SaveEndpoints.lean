import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ChooseStart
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

def saveEndpointsTrace (p : Buffers) : List Event := [⟨p.entry+484,4,[(.write,frame p+144,16)]⟩]

theorem saveEndpoints_run (e : Loaded l a) (h : Tracking a s i item 484 q)
    {st : SpanSweep} (first : reg s 9 = earliestW (some st)) (time : reg s 11 = lastW (some st))
    (prior : bestW (some st) = bestW q.2) :
    ∃ t, Steps (buffers a).entry (saveEndpointsTrace (buffers a)) s t ∧
      Tracking a t i item 488 (q.1,some st) ∧ reg t 11 = lastW (some st) ∧
      reg t 9 = earliestW (some st) := by
  let p := buffers a
  let b := earliestW (some st)
  let n := lastW (some st)
  let t : State := {s with mem := (s.mem.write64 (s.sp+144) (reg s 9)).write64 (s.sp+144+8) (reg s 11),pc := s.pc+4}
  have image := h.toControl.image e
  have g := e.geometry
  have align : s.spAligned = true := by
    apply spAligned_of_mod
    rw [h.sp]
    have aligned := g.frame_align (initial_align e)
    rw [frame_base] at aligned;exact aligned
  have pair : Grant s 121 := by
    refine ⟨align,?_,?_⟩
    · change s.mem.canWrite (s.sp+144) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room g 144 8 (by decide) (by decide)))
    · change s.mem.canWrite (s.sp+144+8) 8 = true
      rw [h.sp,h.writes.writeable,BitVec.add_assoc]
      exact e.writable _ _ (.inr (stack_room g 152 8 (by decide) (by decide)))
  have path := scalarStep (s := s) ⟨121,by decide⟩ image h.running h.pc pair (.stop t)
  have mem : t.mem = putLocal p (putLocal p s.mem 32 b) 40 n := by
    change (s.mem.write64 (s.sp+144) (reg s 9)).write64 (s.sp+144+8) (reg s 11) = _
    simp only [h.sp,first,time,b,n,putLocal,localWord,slot,p,BitVec.add_assoc]
    <;> rfl
  have pct : t.pc = p.entry + 488 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have g := e.geometry
  have saved := (h.saved.put g 32 (by decide) b).put g 40 (by decide) n
  have stack := (local_frame g s.mem 32 (by decide) b).trans (local_frame g _ 40 (by decide) n)
  rw [← mem] at saved stack
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 64) (apart : j+8 ≤ 32 ∨ 40+8 ≤ j) :
      getLocal p t.mem j = getLocal p s.mem j := by
    rw [mem,local_keep g _ 40 j (by decide) fit (by omega)]
    exact local_keep g _ 32 j (by decide) fit (by omega) _
  have low : getLocal p t.mem 32 = b := by
    rw [mem,local_keep g _ 40 32 (by decide) (by decide) (by decide),local_written g _ 32 (by decide)]
  have high : getLocal p t.mem 40 = n := by rw [mem,local_written g _ 40 (by decide)]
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
    low,
    high,
    by change _ = bestW (some st);rw [prior];exact (safe 48 (by decide) (by decide)).trans h.span,
    (safe 16 (by decide) (by decide)).trans h.history,
    (safe 24 (by decide) (by decide)).trans h.remaining,
    h.record⟩,
    time,first⟩
  simpa only [saveEndpointsTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.ARM64
