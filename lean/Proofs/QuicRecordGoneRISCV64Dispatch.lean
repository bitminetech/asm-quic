import Proofs.QuicRecordGoneRISCV64FrameStart
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def handlerTrace (a : Invocation) :=
  let p := buffers a
  testTrace p ++ (chooseTrace p ++
    if (req a).acknowledged then [callEvent p .ack]
    else lossTrace p (recordPtr a) ++ [callEvent p .loss])

theorem handler_start (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 160) (hi : i < (frames a).length)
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
    obtain ⟨w,loss,hw,vw⟩ := loss_run e hv mode res (fresh_view vv (fresh_view vu prev))
    obtain ⟨enter,start,vt⟩ := frame_start e .loss hw.toPrepared (fun _ => ⟨hw.second,hw.third⟩)
    exact ⟨_,test.append (choose.append (loss.append enter)),start,
      vt.trans (vw.trans (vv.trans vu))⟩
  · simp only [mode,↓reduceIte] at hv ⊢
    obtain ⟨enter,start,vt⟩ := frame_start e .ack hv (fun eq => False.elim (Site.noConfusion eq))
    exact ⟨_,test.append (choose.append enter),start,vt.trans (vv.trans vu)⟩

def resumeTrace (p : Buffers) : List Event :=
  [event p 182]

theorem resume_ack (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 182) :
    ∃ t, Steps (buffers a).entry (resumeTrace (buffers a)) s t ∧
      Cursor a t i 200 ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have pc : At (a := a) l s 182 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_jal (dest := 200) e pc (by decide) 18 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨⟨jump_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by unfold AtSite;rw [buffer_entry e];exact br.2.pc,
    jump_keeps h.base (by decide) (by decide),jump_keeps h.recPtr (by decide) (by decide),
    jump_keeps h.connPtr (by decide) (by decide),jump_keeps h.ack (by decide) (by decide),
    h.scratch.jumpStep,jump_keeps h.cursor (by decide) (by decide),
    jump_keeps h.remaining (by decide) (by decide)⟩,fun _ _ => rfl⟩
  unfold resumeTrace event
  rw [buffer_entry e];exact br.1

end Quic.RecordGone.RISCV64