import Proofs.QuicDetectLossLocation
import Proofs.QuicRefAckedForce
import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Execute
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
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.StreamAcked.Registered (Path Forced)
variable {u : Cpu}

theorem wrapper_det {p : Address} {e f : Event} (a : Steps p [e] s t) (b : Steps p [f] s u) : t = u := by
  cases a with
  | wrapper site pc live fetch rest =>
    cases rest
    cases b with
    | wrapper site' pc' live' fetch' tail =>
      cases tail
      rename_i i _ j _
      have small (k : Nat) (hk : k ∈ x86Sites) : k < 2^64 :=
        of_decide_eq_true (List.all_eq_true.mp
          (show x86Sites.all (fun q => decide (q < 2^64)) = true by decide +kernel) k hk)
      have eq := pc.symm.trans pc'
      change p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 j at eq
      have eq' : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
      have same := congrArg BitVec.toNat eq'
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small i site),
        Nat.mod_eq_of_lt (small j site')] at same
      subst j
      rw [fetch] at fetch'
      cases fetch'
      rfl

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
  | @wrapper s t i op es site pc live fetch rest ih =>
    refine .next (wrapper_forced e ⟨s.rip,rfl,?_⟩ (Steps.wrapper site pc live fetch (.stop _))) ih
    rw [pc]
    have fit : i < ((buffers a).code os.profile).size := by
      rw [code_size]
      exact of_decide_eq_true (List.all_eq_true.mp
        (show x86Sites.all (fun q => decide (q < 709)) = true by decide +kernel) i site)
    exact offset_in e.geometry.codeValid
      (show inside ((buffers a).code os.profile) (buffers a).entry _ from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit

theorem Launched.location {k : Site} (h : Launched a k s) (e : Loaded l a) :
    place a z (some k) s := by
  change pcOf s = some (z.calls.load k).actualEntry ∧
    linkOf s = some (continuation (z.calls.load k))
  rw [destination (bound_calls e _),continuation_eq (bound_calls e _)]
  exact ⟨congrArg some h.pc,congrArg some h.link⟩

end Quic.DetectLoss.Machine.X86_64
