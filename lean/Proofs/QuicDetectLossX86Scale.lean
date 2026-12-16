import Proofs.QuicDetectLossX86DelayOps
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def scaleTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 123,3,[]⟩,⟨addr p.entry 126,4,[]⟩,⟨addr p.entry 130,3,[]⟩,⟨addr p.entry 133,2,[]⟩]

theorem scale_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Maximum a s) :
    ∃ t, Steps (buffers a).entry (scaleTrace (buffers a)) s t ∧
      Scaled a t (if (scaledW a.input.x).toNat < (maxW a.input.x).toNat then 135 else 144) := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with r13 := s.regs.rax},rip := addr p.entry 126}
  let v : Cpu := {shift3 u .r13 .shr with rip := addr p.entry 130}
  let w : Cpu := {v with regs := {v.regs with r13 := v.regs.r13 + v.regs.rax},
                          flags := Flags.add .q v.regs.r13 v.regs.rax v.flags, rip := addr p.entry 133}
  let t : Cpu := {w with rip := addr p.entry (if !w.flags.cf then 144 else 135)}
  have path : Steps p.entry (scaleTrace p) s t :=
    scalarStep (s := s) 123 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 123 ≠ 708) h))
      (scalarStep (s := u) 126 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 126 ≠ 708) h))
        (scalarStep (s := v) 130 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 130 ≠ 708) h))
          (scalarStep (s := w) 133 (by decide) image rfl h.running code
            targets.space targets.record targets.retire targets.congestion targets.persistent
            (fun h => False.elim ((by decide : 133 ≠ 708) h)) (.stop t))))
  have shifted : v.regs.r13 = maxW a.input.x >>> (3 : Nat) := congrArg (fun r : Address => r >>> (3 : Nat)) h.rtt
  have amount : v.regs.r13 + v.regs.rax = scaledW a.input.x := by
    rw [shifted,show v.regs.rax = maxW a.input.x from h.rtt,BitVec.add_comm];rfl
  have flag : w.flags.cf = decide ((scaledW a.input.x).toNat < (maxW a.input.x).toNat) := by
    change (Flags.add .q v.regs.r13 v.regs.rax v.flags).cf = _
    rw [addCarry,amount,show v.regs.rax = maxW a.input.x from h.rtt]
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,amount⟩
  change addr p.entry (if !w.flags.cf then 144 else 135) = _
  rw [flag]
  by_cases high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat <;> simp [high,p]

end Quic.DetectLoss.Machine.X86_64
