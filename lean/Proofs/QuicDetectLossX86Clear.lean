import Proofs.QuicDetectLossX86Timer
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

def clearTrace (p : Buffers) (ptr : Address) : List Event :=
  [⟨addr p.entry 60,5,[(.read,frame p+56,8)]⟩,⟨addr p.entry 65,4,[]⟩,
    ⟨addr p.entry 69,3,[]⟩,⟨addr p.entry 72,9,[(.write,ptr+56,8)]⟩]

theorem clear_run (e : Loaded l a) (targets : Targets (buffers a)) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (clearTrace (buffers a) (spacePtr a)) s t ∧ Reset a t := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)}, rip := addr p.entry 65}
  let v : Cpu := {u with regs := {u.regs with rax := s.regs.rbx + u.regs.rax}, rip := addr p.entry 69}
  let w : Cpu := {v with regs := {v.regs with r12 := v.regs.rax}, rip := addr p.entry 72}
  let t : Cpu := {w with mem := s.mem.writeSize .q (w.regs.r12+56) (-1), rip := addr p.entry 81}
  have path :=
    scalarStep (s := s) 60 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 60 ≠ 708) h))
      (scalarStep (s := u) 65 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 65 ≠ 708) h))
        (scalarStep (s := v) 69 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 69 ≠ 708) h))
          (scalarStep (s := w) 72 (by decide) image rfl h.running code
            targets.space targets.record targets.retire targets.congestion targets.persistent
            (fun h => False.elim ((by decide : 72 ≠ 708) h)) (.stop t))))
  have ptr : w.regs.r12 = spacePtr a := by
    change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+56) = _
    rw [h.sp,h.connPtr,show s.mem.readSize .q (frame p+56) = spaceResult a from h.result];rfl
  have mem : t.mem = s.mem.writeSize .q (spacePtr a+56) (-1) := by
    change s.mem.writeSize .q (w.regs.r12+56) (-1) = _
    rw [ptr]
  have done := h.toControl.store (t := t) e h.view (timer_field a) (-1) mem h.running h.sp h.fixed
  refine ⟨t,?_,done.1,rfl,h.base,h.index,h.connPtr,ptr,done.2⟩
  simpa only [clearTrace,observe,ptr,h.sp] using path

end Quic.DetectLoss.Machine.X86_64
