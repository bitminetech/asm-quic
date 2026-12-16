import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ScanRounds
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

structure CCFrame (a : Invocation os) (s : State) (off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) a.input.x.occupied.length (arena a s)
  base : reg s 27 = (buffers a).state
  connPtr : reg s 19 = (connection a)
  latest : reg s 26 = (lossWord a.input.x)
  span : getLocal (buffers a) s.mem 48 = (spanWord a.input.x)

theorem Scanning.finalWords (h : Scanning a s a.input.x.occupied.length 540)
    (valid : a.input.x.space ≤ 2) : CCFrame a s 540 := by
  refine ⟨h.toControl,h.pc,h.progress,h.base,h.connPtr,?_,?_⟩
  · have loss := h.latest
    rw [latestLossW,prefix_complete] at loss
    exact loss
  · have span := h.span
    rw [a.input.maxSpan valid] at span
    exact span

theorem cc_test (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : CCFrame a s 540) :
    ∃ t, Steps (buffers a).entry (skipCCTrace (buffers a)) s t ∧
      CCFrame a t (if lastLoss a.input.x = 0 then 564 else 544) := by
  let p := buffers a
  have isZero : lossWord a.input.x = 0 ↔ lastLoss a.input.x = 0 := by
    rw [← a.input.lossValue valid]
    exact ⟨fun h => by rw [h];rfl,fun h => BitVec.eq_of_toNat_eq h⟩
  let t : State := {s with pc := p.entry + BitVec.ofNat 64 (if lastLoss a.input.x = 0 then 564 else 544)}
  have eq : scalar s 135 = t := by
    have z : s.readReg64 (.gpr 26#5) = lossWord a.input.x := h.latest
    have pc : s.pc = p.entry+540 := h.pc
    change (program 0).evalInst (.cbz .W64 false (.gpr 26) 24) s = _
    by_cases zero : lastLoss a.input.x = 0
    · have test := isZero.mpr zero
      simp [Program.evalInst,execInstWithSvc,State.readReg,z,test,t,pc,zero,BitVec.add_assoc,State.setPC]
    · have test := mt isZero.mp zero
      simp [Program.evalInst,execInstWithSvc,State.readReg,z,test,t,pc,zero,BitVec.add_assoc,State.setPC,State.advancePC] <;> exact test
  have path := scalarStep (s := s) ⟨135,by decide⟩ (h.toControl.image e) h.running h.pc trivial (.stop (scalar s 135))
  rw [eq] at path
  exact ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.progress,h.base,h.connPtr,h.latest,h.span⟩⟩

end Quic.DetectLoss.Machine.ARM64
