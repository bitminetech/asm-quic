import Proofs.QuicDetectLossRISCV64Scale
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def saturatedTrace (p : Buffers) := [event p 110,event p 112,event p 136]

theorem saturated_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat) (h : Scaled a s 110) :
    ∃ t, Steps (buffers a).entry (saturatedTrace (buffers a)) s t ∧ WithCutoff a t := by
  have pc : At (a := a) l s 110 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 20) e pc (by decide) (by decide) (by decide) 0 rfl (-1) rfl
  let u := regStep l.actualEntry 110 s 20 (-1)
  have cu : At (a := a) l u 112 := li.2
  have jump := one_jal (dest := 136) e cu (by decide) 24 rfl (pc_relative _ _ rfl) (by decide)
  let v := jumpStep l.actualEntry 112 u (address l.actualEntry 136)
  have cv : At (a := a) l v 136 := jump.2
  have fin := one_addi (src := 0) (dst := 21) e cv (by decide) (by decide) (by decide) 0 rfl (-1) rfl
  let t := regStep l.actualEntry 136 v 21 (-1)
  have sat := saturated a.input valid high
  have d : HasWord u 20 (-1) := word_set (by decide) _
  refine ⟨t,?_,⟨⟨regStep_keeps (jump_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),fin.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact fin.2.pc,
    regStep_keeps (jump_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (jump_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (jump_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.jumpStep.regStep,
    regStep_keeps (jump_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (jump_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,?_,?_⟩
  · unfold saturatedTrace event
    rw [buffer_entry e]
    exact li.1.append (jump.1.append fin.1)
  · rw [sat.1]
    exact regStep_keeps (jump_keeps (d) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · rw [sat.2]
    exact word_set (by decide) _

end Quic.DetectLoss.Machine.RISCV64
