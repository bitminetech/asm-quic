import Proofs.QuicDetectLossX86Scale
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

def saturatedTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 135,7,[]⟩,⟨addr p.entry 142,2,[]⟩,⟨addr p.entry 171,7,[]⟩]

theorem saturated_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    (high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat) (h : Scaled a s 135) :
    ∃ t, Steps (buffers a).entry (saturatedTrace (buffers a)) s t ∧ WithCutoff a t := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with r13 := -1},rip := addr p.entry 142}
  let v : Cpu := {u with rip := addr p.entry 171}
  let t : Cpu := {v with regs := {v.regs with rax := -1},rip := addr p.entry 178}
  have path : Steps p.entry (saturatedTrace p) s t :=
    scalarStep (s := s) 135 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 135 ≠ 708) h))
      (scalarStep (s := u) 142 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 142 ≠ 708) h))
        (scalarStep (s := v) 171 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 171 ≠ 708) h)) (.stop t)))
  have sat := saturated a.input valid high
  exact ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,sat.1.symm,sat.2.symm⟩

end Quic.DetectLoss.Machine.X86_64
