import Proofs.QuicDetectLossLocation
import Proofs.QuicRefAckedForce
import Expected.QuicDetectLossARM64Checked
import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Execute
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
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.StreamAcked.Registered (Path Forced)
variable {u : State}

theorem wrapper_det {p : Address} {e f : Event} (a : Steps p [e] s t) (b : Steps p [f] s u) : t = u := by
  cases a with
  | wrapper pc step rest =>
    cases rest
    cases b with
    | wrapper pc' step' tail =>
      cases tail
      have noExtern : (program p).externAt? s.pc = none := rfl
      cases step <;> cases step'
      all_goals simp_all
      all_goals congr

theorem forced_at (e : Loaded l a) {k : Option Site} (loc : place a z k s)
    (run : executeAt a z k s t) (det : ∀ u, executeAt a z k s u → t = u) :
    Forced (stepAt a z) s t := by
  refine ⟨⟨k,loc,run⟩,?_⟩
  rintro u ⟨j,other,next⟩
  cases (bound_calls e z.calls).location loc other
  exact det u next

theorem wrapper_forced (e : Loaded l a) (loc : place a z none s)
    {ev : Event} (run : Steps (buffers a).entry [ev] s t) : Forced (stepAt a z) s t := by
  refine forced_at e loc (show ∃ v, Steps (buffers a).entry [v] s t from ⟨_,run⟩) ?_
  intro u other
  obtain ⟨_,step⟩ := other
  exact wrapper_det run step

theorem Steps.forced (e : Loaded l a) (z : Deployment l a) {es : List Event}
    (path : Steps (buffers a).entry es s t) : Path (Forced (stepAt a z)) s t := by
  induction path with
  | stop => exact .refl _
  | @wrapper s u t i es pc step rest ih =>
    refine .next (wrapper_forced e ⟨s.pc,rfl,?_⟩ (Steps.wrapper pc step (.stop _))) ih
    rw [pc]
    have fit : (4 * i.val) < ((buffers a).code os.profile).size := by
      rw [code_size]
      have lim : i.val < 156 := i.isLt
      omega
    exact offset_in e.geometry.codeValid
      (show inside ((buffers a).code os.profile) (buffers a).entry _ from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit

theorem Launched.location {k : Site} (h : Launched a k s) (e : Loaded l a) :
    place a z (some k) s := by
  change pcOf s = some (z.calls.load k).actualEntry ∧
    linkOf s = some (continuation (z.calls.load k))
  rw [destination (bound_calls e _),continuation_eq (bound_calls e _)]
  exact ⟨congrArg some h.pc,congrArg some h.link⟩

end Quic.DetectLoss.Machine.ARM64
