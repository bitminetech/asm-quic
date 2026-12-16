import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCGate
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


variable {d : Children l} {off : Nat}

def ccStageTrace (p : Buffers) : List Event := [⟨p.entry+544,4,[(.write,frame p+96,8)]⟩]

theorem cc_stage (e : Loaded l a) (h : CCFrame a s 544) :
    ∃ t, Steps (buffers a).entry (ccStageTrace (buffers a)) s t ∧
      CCFrame a t 548 ∧ getWork (buffers a) t.mem 0 = lossWord a.input.x := by
  let p := buffers a
  let val := lossWord a.input.x
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  let t : State := {s with mem := s.mem.write64 (s.sp+96) (reg s 26),pc := s.pc+4}
  have grant : Grant s 136 := by
    refine ⟨spAligned_of_mod _ ?_,?_⟩
    · rw [h.sp]
      have al := e.geometry.frame_align (initial_align e)
      rw [frame_base] at al;exact al
    · change s.mem.canWrite (s.sp+96) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room e.geometry 96 8 (by decide) (by decide)))
  have pct : t.pc = p.entry + 548 := by
    have pc : s.pc = p.entry + 544 := h.pc
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨136,by decide⟩ (h.toControl.image e) h.running h.pc grant (.stop t)
  have fixed : Fixed a t := ⟨h.fixed.1,h.fixed.2⟩
  have mem : t.mem = putWork p s.mem 0 val := by
    change s.mem.write64 (s.sp+96) (reg s 26) = _
    rw [h.sp,h.latest];rfl
  obtain ⟨ct,view,rd⟩ := Control.workStore (t := t) e h.toControl same 0 (by decide)
    val mem h.running h.sp fixed
  have keep := work_keep e.geometry s.mem 0 160 (by decide) (by decide) (by decide) val
  rw [← mem] at keep
  refine ⟨t,?_,⟨ct,pct,h.progress.reframe view,h.base,h.connPtr,h.latest,keep.trans h.span⟩,rd⟩
  simpa only [ccStageTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.ARM64
