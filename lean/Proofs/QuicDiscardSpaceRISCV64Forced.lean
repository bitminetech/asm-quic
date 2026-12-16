import Proofs.QuicDiscardSpaceLocation
import Proofs.QuicRefAckedForce
import Proofs.QuicDiscardSpaceRISCV64Fresh
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {z : Deployment l a}

open Quic.StreamAcked.Registered (Path Forced)
variable {u : RAMMachine}

theorem wrapper_det {p : Address} {e f : Event} (a : Steps p [e] s t) (b : Steps p [f] s u) : t = u := by
  cases a with
  | wrapper site pc step rest =>
    cases rest
    cases b with
    | wrapper site' pc' step' tail =>
      cases tail
      rw [step] at step'
      cases step'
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
  | @wrapper s u t i es site pc step rest ih =>
    refine .next (wrapper_forced e ⟨(address (buffers a).entry i),pc,?_⟩ (Steps.wrapper site pc step (.stop _))) ih
    have fit : i < ((buffers a).code .linuxRV).size := by
      change i < 188
      exact of_decide_eq_true (List.all_eq_true.mp
        (show rvSites.all (fun q => decide (q < 188)) = true by decide +kernel) i site)
    exact offset_in e.geometry.codeValid
      (show inside ((buffers a).code .linuxRV) (buffers a).entry _ from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit

theorem Launched.location {k : Site} (h : Launched a k s) (e : Loaded l a) :
    place a z (some k) s := by
  change s.regs.get? .PC = some (z.calls.load k).actualEntry ∧
    linkOf s = some (continuation (z.calls.load k))
  rw [destination (bound_calls e _),continuation_eq (bound_calls e _)]
  exact ⟨h.pc,h.link⟩

theorem TimerStart.location (h : TimerStart a s) (e : Loaded l a) :
    place a z (some .timer) s := by
  change s.regs.get? .PC = some (z.calls.load .timer).actualEntry ∧
    linkOf s = some (continuation (z.calls.load .timer))
  rw [destination (bound_calls e _),continuation_eq (bound_calls e _)]
  exact ⟨h.pc,h.link⟩

end Quic.DiscardSpace.Machine.RISCV64
