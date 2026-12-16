import Proofs.QuicRecordGoneX86FrameStart
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def handlerTrace (a : Invocation os) :=
  let p := buffers a
  testTrace p ++ (chooseTrace p ++
    if (req a).acknowledged then [callEvent p .ack]
    else lossTrace p os.profile (recordPtr a) ++ [callEvent p .loss])

theorem handler_start (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat}
    (h : Cursor a s i 188) (hi : i < (frames a).length)
    (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    ∃ t, Steps (buffers a).entry (handlerTrace a) s t ∧
      FrameStart a (frameSite a) t i ∧ View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨u,test,hu,vu⟩ := test_run e targets h (Nat.le_of_lt hi)
  rw [if_neg (Nat.ne_of_lt hi)] at hu
  obtain ⟨v,choose,hv,vv⟩ := choose_run e targets hu
  unfold handlerTrace frameSite
  unfold decision at hv
  cases mode : (req a).acknowledged
  · simp only [mode,Bool.false_eq_true,↓reduceIte] at hv ⊢
    obtain ⟨w,loss,hw,vw⟩ := loss_run e targets hv mode res (fresh_view vv (fresh_view vu prev))
    obtain ⟨enter,start,vt⟩ := frame_start e targets .loss hw.toPrepared (fun _ => ⟨hw.second,hw.third⟩)
    exact ⟨_,test.append (choose.append (loss.append enter)),start,
      vt.trans (vw.trans (vv.trans vu))⟩
  · simp only [mode,↓reduceIte] at hv ⊢
    obtain ⟨enter,start,vt⟩ := frame_start e targets .ack hv (fun eq => False.elim (Site.noConfusion eq))
    exact ⟨_,test.append (choose.append enter),start,vt.trans (vv.trans vu)⟩

def resumeTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 214,2,[]⟩]

theorem resume_ack (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat}
    (h : Cursor a s i 214) :
    ∃ t, Steps (buffers a).entry (resumeTrace (buffers a)) s t ∧
      Cursor a t i 233 ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let t := scalar p.entry s 214
  have path := scalarStep (s := s) 214 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 214 ≠ 262) h)) (.stop t)
  exact ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.recPtr,h.connPtr,
    h.ack,h.cursor,h.remaining⟩,fun _ _ => rfl⟩

end Quic.RecordGone.X86_64