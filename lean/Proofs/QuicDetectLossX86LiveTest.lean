import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ReadInfo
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

open Quic.HeapFree.X86_64 (logic flag_zero)

def liveTestTrace (p : Buffers) : List Event := [⟨addr p.entry 349,7,[]⟩,⟨addr p.entry 356,2,[]⟩]

theorem liveTest_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    (h : Visiting a s i item 349) (info : s.regs.rcx = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (liveTestTrace (buffers a)) s t ∧
      Visiting a t i item (if item.live = none then 291 else 358) ∧ t.regs.rcx = infoW a.input item := by
  let p := buffers a
  have dead := info_dead a.input valid h.atSlot
  let u : Cpu := {logic s .q (s.regs.rcx &&& 0x1000000) with rip := addr p.entry 356}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.zf then 291 else 358)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (liveTestTrace p) s t :=
    scalarStep (s := s) 349 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 349 ≠ 708) h))
      (scalarStep (s := u) 356 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 356 ≠ 708) h)) (.stop t))
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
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
    h.record⟩,info⟩
  change addr p.entry (if (logic s .q (s.regs.rcx &&& 0x1000000)).flags.zf then 291 else 358) = _
  simp only [flag_zero,decide_eq_true_eq,info,dead,p]

end Quic.DetectLoss.Machine.X86_64
