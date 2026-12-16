import Proofs.QuicDetectLossPacketFlags
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86LiveSlot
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

def flagShiftTrace (p : Buffers) : List Event := [⟨addr p.entry 447,4,[]⟩]

theorem flagShift_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Visiting a s i item 447)
    (info : s.regs.rcx = infoW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (flagShiftTrace (buffers a)) s t ∧
      Visiting a t i item 451 ∧ t.regs.rcx = flagsW a.input item ∧
      t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  let t : Cpu := {shift24 s .rcx .shr with rip := addr p.entry 451}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (flagShiftTrace p) s t :=
    scalarStep (s := s) 447 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 447 ≠ 708) h)) (.stop t)
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.record⟩,?_,time⟩
  exact congrArg (fun x : Address => x >>> (24 : Nat)) info

end Quic.DetectLoss.Machine.X86_64
