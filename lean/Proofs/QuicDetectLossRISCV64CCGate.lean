import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64ScanRounds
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

structure CCFrame (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) a.input.x.occupied.length (arena a s)
  base : HasWord s 25 ((buffers a).state)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  latest : HasWord s 24 (lossWord a.input.x)
  span : getLocal (buffers a) (bytes a s) 48 = (spanWord a.input.x)

theorem Scanning.finalWords (h : Scanning a s a.input.x.occupied.length 448)
    (valid : a.input.x.space ≤ 2) : CCFrame a s 448 := by
  refine ⟨h.toControl,h.pc,h.progress,h.base,h.connPtr,h.scratch,?_,?_⟩
  · have loss := h.latest
    rw [latestLossW,prefix_complete] at loss
    exact loss
  · have span := h.span
    rw [a.input.maxSpan valid] at span
    exact span

theorem cc_test (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : CCFrame a s 448) :
    ∃ t, Steps (buffers a).entry (skipCCTrace (buffers a)) s t ∧
      CCFrame a t (if lastLoss a.input.x = 0 then 466 else 452) := by
  let p := buffers a
  have isZero : lossWord a.input.x = 0 ↔ lastLoss a.input.x = 0 := by
    rw [← a.input.lossValue valid]
    exact ⟨fun h => by rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have atSite : At (a := a) l s 448 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 24) (rhs := 0) (target := 466) e atSite (by decide)
    .eq 18 (lossWord a.input.x) 0 (by decide) (by decide) h.latest rfl rfl (pc_relative _ _ rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (lossWord a.input.x) 0 =
      decide (lastLoss a.input.x = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,isZero]
  dsimp only at br
  simp only [test,decide_eq_true_eq] at br
  unfold skipCCTrace event
  rw [buffer_entry e]
  by_cases zero : lastLoss a.input.x = 0
  · rw [if_pos zero,if_pos zero] at br
    rw [if_pos zero]
    exact ⟨_,br.1,⟨⟨jump_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by unfold AtSite;rw [buffer_entry e];exact br.2.pc,h.progress,jump_keeps (h.base) (by decide) (by decide),
      jump_keeps (h.connPtr) (by decide) (by decide),
      h.scratch.jumpStep,
      jump_keeps (h.latest) (by decide) (by decide),h.span⟩⟩
  · rw [if_neg zero,if_neg zero] at br
    rw [if_neg zero]
    exact ⟨_,br.1,⟨⟨skip_keeps (h.sp) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by unfold AtSite;rw [buffer_entry e];exact br.2.pc,h.progress,skip_keeps (h.base) (by decide) (by decide),
      skip_keeps (h.connPtr) (by decide) (by decide),
      h.scratch.skipStep,
      skip_keeps (h.latest) (by decide) (by decide),h.span⟩⟩

end Quic.DetectLoss.Machine.RISCV64
