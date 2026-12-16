import Proofs.QuicDetectLossX86Saturated
import Proofs.QuicDetectLossX86Cutoff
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

def timingTrace (a : Invocation os) :=
  let p := buffers a
  measureTrace p (connection a) ++ (maximumTrace p a.input.x ++ (scaleTrace p ++
    if (scaledW a.input.x).toNat < (maxW a.input.x).toNat then saturatedTrace p
    else floorTrace p a.input.x ++ cutoffTrace p a.input.x))

theorem timing_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (h : AckState a s 101) :
    ∃ t, Steps (buffers a).entry (timingTrace a) s t ∧ WithCutoff a t := by
  obtain ⟨u,loads,measured⟩ := measure_run e targets valid h.clock
  obtain ⟨v,comparison,top⟩ := maximum_run e targets measured
  obtain ⟨w,multiply,scaled⟩ := scale_run e targets top
  unfold timingTrace
  by_cases high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat
  · rw [if_pos high] at scaled
    simp only [if_pos high]
    obtain ⟨t,limit,hout⟩ := saturated_run e targets valid high scaled
    exact ⟨t,loads.append (comparison.append (multiply.append limit)),hout⟩
  · rw [if_neg high] at scaled
    simp only [if_neg high]
    obtain ⟨y,minimum,delay⟩ := floor_run e targets high scaled
    obtain ⟨t,subtract,hout⟩ := cutoff_run e targets valid delay
    exact ⟨t,loads.append (comparison.append (multiply.append (minimum.append subtract))),hout⟩

end Quic.DetectLoss.Machine.X86_64
