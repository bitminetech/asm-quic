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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def floorTrace (p : Buffers) (x : Expected.Input) :=
  [event p 114,event p 118] ++ if (1000 : Address).toNat < (scaledW x).toNat then [] else [event p 122]

theorem floor_run (e : Loaded l a)
    (ok : ¬ (scaledW a.input.x).toNat < (maxW a.input.x).toNat) (h : Scaled a s 114) :
    ∃ t, Steps (buffers a).entry (floorTrace (buffers a) a.input.x) s t ∧ DelayReady a t 124 := by
  have pc : At (a := a) l s 114 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have li := one_addi (src := 0) (dst := 5) e pc (by decide) (by decide) (by decide) 0 rfl 1000 rfl
  let u := regStep l.actualEntry 114 s 5 1000
  have cu : At (a := a) l u 118 := li.2
  have scale : HasWord u 20 (scaledW a.input.x) := regStep_keeps h.amount (by decide) (by decide) (by decide)
  have mi : HasWord u 5 1000 := word_set (by decide) _
  have br := one_bltu (lhs := 5) (rhs := 20) (target := 124) e cu (by decide)
    6 1000 (scaledW a.input.x) (by decide) (by decide) mi scale rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [decide_eq_true_eq] at br
  unfold floorTrace event
  rw [buffer_entry e]
  by_cases hi : (1000 : Address).toNat < (scaledW a.input.x).toNat
  · rw [if_pos hi,if_pos hi] at br
    rw [if_pos hi]
    refine ⟨_,li.1.append br.1,⟨⟨jump_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    jump_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.jumpStep,
    jump_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view,
    jump_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,?_⟩
    rw [delay_split_word,if_neg ok,wordMaximum,if_pos hi]
    exact jump_keeps scale (by decide) (by decide)
  · rw [if_neg hi,if_neg hi] at br
    rw [if_neg hi]
    let v := skipStep l.actualEntry 118 u
    have cv : At (a := a) l v 122 := br.2
    have mv := move_reg (src := 5) (dst := 20) e cv (by decide) (by decide) (by decide)
      1000 (skip_keeps mi (by decide) (by decide)) rfl
    let t := regStep l.actualEntry 122 v 20 1000
    refine ⟨t,li.1.append (br.1.append mv.1),⟨⟨regStep_keeps (skip_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),mv.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact mv.2.pc,
    regStep_keeps (skip_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.skipStep.regStep,
    regStep_keeps (skip_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (skip_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,?_⟩
    rw [delay_split_word,if_neg ok,wordMaximum,if_neg hi]
    exact word_set (by decide) _

end Quic.DetectLoss.Machine.RISCV64
