import Proofs.QuicDetectLossARM64Saturated
import Proofs.QuicDetectLossARM64Cutoff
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def timingTrace (a : Invocation os) :=
  let p := buffers a
  measureTrace p (connection a) ++ (maximumTrace p ++ (scaleTrace p ++
    if (scaledW a.input.x).toNat < (maxW a.input.x).toNat then saturatedTrace p
    else floorTrace p ++ cutoffTrace p a.input.x))

theorem timing_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : AckState a s 104) :
    ∃ t, Steps (buffers a).entry (timingTrace a) s t ∧ WithCutoff a t := by
  obtain ⟨u,loads,measured⟩ := measure_run e valid h.clock
  obtain ⟨v,comparison,top⟩ := maximum_run e measured
  obtain ⟨w,multiply,scaled⟩ := scale_run e top
  unfold timingTrace
  by_cases high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat
  · rw [if_pos high] at scaled
    simp only [if_pos high]
    obtain ⟨t,limit,hout⟩ := saturated_run e valid high scaled
    exact ⟨t,loads.append (comparison.append (multiply.append limit)),hout⟩
  · rw [if_neg high] at scaled
    simp only [if_neg high]
    obtain ⟨y,minimum,delay⟩ := floor_run e high scaled
    obtain ⟨t,subtract,hout⟩ := cutoff_run e valid delay
    exact ⟨t,loads.append (comparison.append (multiply.append (minimum.append subtract))),hout⟩

end Quic.DetectLoss.Machine.ARM64
