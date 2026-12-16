import Proofs.QuicRecordGoneARM64FrameStart
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def handlerTrace (a : Invocation os) :=
  let p := buffers a
  testTrace p ++ (chooseTrace p ++
    if (req a).acknowledged then [callEvent p .ack]
    else lossTrace p os.profile ++ [callEvent p .loss])

theorem handler_start (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 148) (hi : i < (frames a).length)
    (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    ∃ t, Steps (buffers a).entry (handlerTrace a) s t ∧
      FrameStart a (frameSite a) t i ∧ View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨u,test,hu,vu⟩ := test_run e h (Nat.le_of_lt hi)
  rw [if_neg (Nat.ne_of_lt hi)] at hu
  obtain ⟨v,choose,hv,vv⟩ := choose_run e hu
  unfold handlerTrace frameSite
  unfold decision at hv
  cases mode : (req a).acknowledged
  · simp only [mode,Bool.false_eq_true,↓reduceIte] at hv ⊢
    obtain ⟨w,loss,hw,vw⟩ := loss_run e hv
    obtain ⟨enter,start,vt⟩ := frame_start e .loss hw.toPrepared (fun _ => ⟨hw.second,hw.third⟩)
    exact ⟨_,test.append (choose.append (loss.append enter)),start,
      vt.trans (vw.trans (vv.trans vu))⟩
  · simp only [mode,↓reduceIte] at hv ⊢
    obtain ⟨enter,start,vt⟩ := frame_start e .ack hv (fun eq => False.elim (Site.noConfusion eq))
    exact ⟨_,test.append (choose.append enter),start,vt.trans (vv.trans vu)⟩

def resumeTrace (p : Buffers) : List Event :=
  [⟨p.entry+176,4,[]⟩]

theorem resume_ack (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 176) :
    ∃ t, Steps (buffers a).entry (resumeTrace (buffers a)) s t ∧
      Cursor a t i 196 ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  let t := scalar s 44
  have pc : s.pc = p.entry+176 := h.pc
  have path := scalarStep (s := s) ⟨44,by decide⟩ (h.image e) h.running pc trivial (.stop t)
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,
    h.ack,h.detail,h.cursor,h.remaining⟩,fun _ _ => rfl⟩
  change s.pc + 20 = _
  rw [pc,BitVec.add_assoc];rfl

end Quic.RecordGone.ARM64