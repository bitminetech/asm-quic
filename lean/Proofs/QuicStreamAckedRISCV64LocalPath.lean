import Proofs.QuicStreamAckedRISCV64Det
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a} {u : RAMMachine}

theorem Steps.raw (e : Loaded l a) (d : Children l) {es : List Event}
    (path : Steps (buffers a).entry es s t) : Path (stepAt a d) s t := by
  induction path with
  | stop => exact .refl _
  | @wrapper s u t i es site pc step rest ih =>
    refine .next ⟨none,⟨(address (buffers a).entry i),pc,?_⟩,⟨_,Steps.wrapper site pc step (.stop _)⟩⟩ ih
    have fit : i < ((buffers a).code .linuxRV).size := by
      change i < 204
      exact of_decide_eq_true (List.all_eq_true.mp
        (show rvSites.all (fun q => decide (q < 204)) = true by decide +kernel) i site)
    exact offset_in e.geometry.codeValid
      (show inside ((buffers a).code .linuxRV) (buffers a).entry _ from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit

theorem add_path {b : Bool} {es : List Quic.CrxTouches.Registered.Obs}
    (run : InsertRun insertModel (d.load (addSite b)) (insertCall a s) es t) : Path (stepAt a d) s t := by
  have h : RangesAdd.RISCV64.Admitted (d.load (addSite b)) (insertCall a s) := run.entered.1
  refine Path.single ⟨some (addSite b),⟨h.pc,?_⟩,?_⟩
  · exact h.link
  · cases b <;> exact ⟨es,run.run,run.done⟩

theorem Route.raw (e : Loaded l a) {xs : List Part} (route : Route a d xs s t) :
    Path (stepAt a d) s t := by
  induction route with
  | straight steps => exact steps.raw e d
  | child b run => exact add_path (b := b) run
  | append _ _ left right => exact left.append right

theorem raw_unique (h : Ready l a z) (x : rawReturn a z.children t) (y : rawReturn a z.children u) :
    t = u := by
  have e := h.loaded
  have no (s : RAMMachine) (pc : pcOf s = some (buffers a).ret) (w : RAMMachine) :
      ¬ stepAt a z.children s w := by
    rintro ⟨k,loc,_⟩
    rw [pc] at loc
    exact (bound_calls e z.children).terminal e.incoming.2.1 (buffer_return e) e.geometry.returns k loc
  exact Path.unique (raw_det h) x.1 y.1 (no t x.2) (no u y.2)

end Quic.StreamAcked.RISCV64
