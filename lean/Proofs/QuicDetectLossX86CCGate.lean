import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ScanRounds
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


variable {d : Children l} {off : Nat}

structure CCFrame (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) a.input.x.occupied.length (arena a s)
  base : s.regs.r15 = (buffers a).state
  connPtr : s.regs.rbx = (connection a)
  latest : s.mem.readSize .q (slot (buffers a) 24) = (lossWord a.input.x)
  span : s.mem.readSize .q (slot (buffers a) 96) = (spanWord a.input.x)

theorem Scanning.finalWords (h : Scanning a s a.input.x.occupied.length 636)
    (valid : a.input.x.space ≤ 2) : CCFrame a s 636 := by
  refine ⟨h.toControl,h.pc,h.progress,h.base,h.connPtr,?_,?_⟩
  · have loss := h.latest
    rw [latestLossW,prefix_complete] at loss
    exact loss
  · have span := h.span
    rw [a.input.maxSpan valid] at span
    exact span

theorem cc_test (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (h : CCFrame a s 636) :
    ∃ t, Steps (buffers a).entry (skipCCTrace (buffers a)) s t ∧
      CCFrame a t (if lastLoss a.input.x = 0 then 664 else 644) := by
  let p := buffers a
  have isZero : lossWord a.input.x = 0 ↔ lastLoss a.input.x = 0 := by
    rw [← a.input.lossValue valid]
    exact ⟨fun h => by rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  have pc := h.pc
  have image := h.toControl.image e
  have code := canonical_code e
  let u := scalar p.entry s 636
  let t := scalar p.entry u 642
  have path :=
    scalarStep (s := s) 636 (by decide) image pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 636 ≠ 708) h))
      (scalarStep (s := u) 642 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 642 ≠ 708) h)) (.stop t))
  have flag : u.flags.zf = true ↔ lastLoss a.input.x = 0 := by
    change (HeapFree.X86_64.cmp s .q (s.mem.readSize .q (s.regs.rsp+24)) 0).flags.zf = true ↔ _
    rw [HeapFree.X86_64.comparison_zero,decide_eq_true_eq,h.sp]
    exact (congrArg (· = (0 : Address)) h.latest).to_iff.trans isZero
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.progress,h.base,h.connPtr,h.latest,h.span⟩⟩
  · simpa only [skipCCTrace,observe,h.sp,slot] using path
  · change addr p.entry (if u.flags.zf then 664 else 644) = addr p.entry _
    simp only [flag]

end Quic.DetectLoss.Machine.X86_64
