import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86GapTest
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

open Quic.HeapFree.X86_64 (cmp comparison_zero)

def sentinelTestTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 404,5,[(.read,frame p,8)]⟩,⟨addr p.entry 409,2,[]⟩]

theorem sentinelTest_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Visiting a s i item 404)
    (info : s.regs.rcx = infoW a.input item) (pn : s.regs.rdx = packetNumberW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (sentinelTestTrace (buffers a)) s t ∧
      Visiting a t i item (if cutoffW a.input.x = unset then 417 else 411) ∧
      t.regs.rcx = infoW a.input item ∧
      t.regs.rdx = packetNumberW a.input item ∧
      t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  let u : Cpu := {cmp s .q (s.mem.readSize .q s.regs.rsp) (-1) with rip := addr p.entry 409}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.zf then 417 else 411)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 404 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 404 ≠ 708) h))
      (scalarStep (s := u) 409 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 409 ≠ 708) h)) (.stop t))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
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
    h.record⟩,info,pn,time⟩
  · simpa only [sentinelTestTrace,observe,h.sp] using path
  · have st : s.mem.readSize .q s.regs.rsp = cutoffW a.input.x := by
      rw [h.sp];simpa [slot] using h.cutoff
    have flag : u.flags.zf = decide (cutoffW a.input.x = unset) := by
      change (cmp s .q (s.mem.readSize .q s.regs.rsp) unset).flags.zf = _
      rw [comparison_zero,st]
    change addr p.entry (if u.flags.zf then 417 else 411) = _
    simp [flag,p]

end Quic.DetectLoss.Machine.X86_64
