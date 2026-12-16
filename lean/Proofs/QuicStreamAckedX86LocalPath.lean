import Proofs.QuicStreamAckedX86Det
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a} {u : Cpu}

theorem Steps.raw (e : Loaded l a) (d : Children l) {es : List Event}
    (path : Steps (buffers a).entry es s t) : Path (stepAt a d) s t := by
  induction path with
  | stop => exact .refl _
  | @wrapper s t i op es site pc live fetch rest ih =>
    refine .next ⟨none,⟨s.rip,rfl,?_⟩,⟨_,Steps.wrapper site pc live fetch (.stop _)⟩⟩ ih
    rw [pc]
    have fit : i < ((buffers a).code os.profile).size := by
      rw [code_size]
      exact of_decide_eq_true (List.all_eq_true.mp
        (show x86Sites.all (fun q => decide (q < 223)) = true by decide +kernel) i site)
    exact offset_in e.geometry.codeValid
      (show inside ((buffers a).code os.profile) (buffers a).entry _ from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit

theorem add_path {b : Bool} {es : List Quic.CrxTouches.Registered.Obs}
    (run : InsertRun (insertModel os) (d.load (addSite b)) s es t) : Path (stepAt a d) s t := by
  have h : RangesAdd.X86_64.Admitted os.profile (d.load (addSite b)) s := run.entered.1
  refine Path.single ⟨some (addSite b),⟨congrArg some h.pc,?_⟩,?_⟩
  · cases os <;> exact congrArg some h.continuation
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
  have no (s : Cpu) (pc : pcOf s = some (buffers a).ret) (w : Cpu) :
      ¬ stepAt a z.children s w := by
    rintro ⟨k,loc,_⟩
    rw [pc] at loc
    exact (bound_calls e z.children).terminal e.incoming.2.1 e.returning e.geometry.returns k loc
  exact Path.unique (raw_det h) x.1 y.1 (no t x.2) (no u y.2)

end Quic.StreamAcked.X86_64
