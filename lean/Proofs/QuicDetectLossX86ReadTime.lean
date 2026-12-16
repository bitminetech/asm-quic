import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SpaceTest
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

def readTimeTrace (p : Buffers) (b : Address) : List Event := [⟨addr p.entry 386,4,[(.read,b+8,8)]⟩]

theorem readTime_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (h : Visiting a s i item 386)
    (info : s.regs.rcx = infoW a.input item) (pn : s.regs.rdx = packetNumberW a.input item) :
    ∃ t, Steps (buffers a).entry (readTimeTrace (buffers a) (slotPtr (buffers a) item)) s t ∧
      Visiting a t i item 390 ∧ t.regs.rcx = infoW a.input item ∧ t.regs.rdx = packetNumberW a.input item ∧ t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  have f : Field p (slotPtr p item+8) (item.offset+8) := by
    exact a.input.slotField valid h.atSlot 8 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).slot_word valid store h.atSlot 8 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  let t : Cpu := {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rax+8)},rip := addr p.entry 390}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 386 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 386 ≠ 708) h)) (.stop t)
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.record⟩,info,pn,?_⟩
  · simpa only [readTimeTrace,observe,h.record] using path
  · change s.mem.readSize .q (s.regs.rax+8) = _
    rw [h.record];exact val

end Quic.DetectLoss.Machine.X86_64
