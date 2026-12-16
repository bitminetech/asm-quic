import Proofs.QuicDetectLossX86Clock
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def measureTrace (p : Buffers) (c : Address) : List Event :=
  [⟨addr p.entry 101,7,[(.read,c+2256,8)]⟩,⟨addr p.entry 108,7,[(.read,c+2272,8)]⟩]

theorem measure_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (h : ClockState a s 101) :
    ∃ t, Steps (buffers a).entry (measureTrace (buffers a) (connection a)) s t ∧ Measured a t := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2256)},rip := addr p.entry 108}
  let t : Cpu := {u with regs := {u.regs with rcx := u.mem.readSize .q (u.regs.rbx+2272)},rip := addr p.entry 115}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 101 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 101 ≠ 708) h))
      (scalarStep (s := u) 108 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 108 ≠ 708) h)) (.stop t))
  have f : Field p (connection a+2256) (a.input.c+2256) := a.input.connField 2256 (by decide) (by decide)
  have g : Field p (connection a+2272) (a.input.c+2272) := a.input.connField 2272 (by decide) (by decide)
  have ptr : u.regs.rbx = connection a := h.connPtr
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,?_,?_⟩
  · simpa only [measureTrace,observe,h.connPtr,ptr] using path
  · change s.mem.readSize .q (s.regs.rbx+2256) = _
    rw [h.connPtr,prior_word h.view e f];exact a.input.latest valid
  · change s.mem.readSize .q (s.regs.rbx+2272) = _
    rw [h.connPtr,prior_word h.view e g];exact a.input.smooth valid

end Quic.DetectLoss.Machine.X86_64
