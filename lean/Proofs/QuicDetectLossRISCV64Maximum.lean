import Proofs.QuicDetectLossRISCV64Measure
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

def maximumTrace (p : Buffers) (x : Expected.Input) :=
  [event p 94] ++ if (smoothW x).toNat < (latestW x).toNat then [] else [event p 98]

theorem maximum_run (e : Loaded l a) (h : Measured a s) :
    ∃ t, Steps (buffers a).entry (maximumTrace (buffers a) a.input.x) s t ∧ Maximum a t := by
  let p := buffers a
  have pc : At (a := a) l s 94 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_bltu (lhs := 6) (rhs := 5) (target := 100) e pc (by decide)
    6 (smoothW a.input.x) (latestW a.input.x) (by decide) (by decide) h.smooth h.recent rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  unfold maximumTrace event
  rw [buffer_entry e]
  by_cases hi : (smoothW a.input.x).toNat < (latestW a.input.x).toNat
  · rw [if_pos hi,if_pos hi] at br
    rw [if_pos hi]
    refine ⟨_,br.1,⟨⟨jump_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    jump_keeps (h.base) (by decide) (by decide),
    jump_keeps (h.index) (by decide) (by decide),
    jump_keeps (h.connPtr) (by decide) (by decide),
    h.scratch.jumpStep,
    jump_keeps (h.ptr) (by decide) (by decide),h.view,
    jump_keeps (h.number) (by decide) (by decide)⟩,?_⟩
    rw [maxW,wordMaximum,if_pos hi]
    exact jump_keeps h.recent (by decide) (by decide)
  · rw [if_neg hi,if_neg hi] at br
    rw [if_neg hi]
    let u := skipStep l.actualEntry 94 s
    have cu : At (a := a) l u 98 := br.2
    have mv := move_reg (src := 6) (dst := 5) e cu (by decide) (by decide) (by decide)
      (smoothW a.input.x) (skip_keeps h.smooth (by decide) (by decide)) rfl
    let t := regStep l.actualEntry 98 u 5 (smoothW a.input.x)
    refine ⟨t,br.1.append mv.1,⟨⟨regStep_keeps (skip_keeps (h.sp) (by decide) (by decide)) (by decide) (by decide) (by decide),mv.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact mv.2.pc,
    regStep_keeps (skip_keeps (h.base) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.index) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (h.connPtr) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.skipStep.regStep,
    regStep_keeps (skip_keeps (h.ptr) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (skip_keeps (h.number) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,?_⟩
    rw [maxW,wordMaximum,if_neg hi]
    exact word_set (by decide) _

end Quic.DetectLoss.Machine.RISCV64
