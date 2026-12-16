import Proofs.QuicDiscardSpaceX86Forced
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {z : Deployment l a}

open Quic.StreamAcked.Registered (Path Forced)
variable {u : Cpu}

theorem Walk.forced (e : Loaded l a) {log} (h : Walk a z s log t) :
    Path (Forced (stepAt a z)) s t := by
  induction h with
  | stop => exact .refl _
  | join _ _ first rest => exact first.append rest
  | block segment => exact segment.steps.forced e z
  | space site run =>
    exact .next (forced_at e site run.raw (fun _ other => spaceRaw_unique run.raw other)) (.refl _)
  | records site run =>
    exact .next (forced_at e site run.1 (fun _ other =>
      SetLossTimer.RFC9002.First.unique run.1 other)) (.refl _)
  | @release s t es k site run unique =>
    cases k <;> exact .next (forced_at e site ⟨es,run⟩ unique) (.refl _)
  | timer site run =>
    exact .next (forced_at e site run.1 (fun _ other =>
      SetLossTimer.RFC9002.First.unique run.1 other)) (.refl _)

theorem Checked.forced (e : Loaded l a) {log} (h : Checked a z log t) :
    Path (Forced (stepAt a z)) a.initial t := Walk.forced e h

theorem terminal (e : Loaded l a) (pc : pcOf s = some (buffers a).ret) (t : Cpu) :
    ¬ stepAt a z s t := by
  rintro ⟨k,loc,_⟩
  unfold place at loc
  rw [pc] at loc
  have ret : (buffers a).ret = continuation l := by
    exact e.returning
  exact (bound_calls e z.calls).terminal e.incoming ret e.geometry.returns k loc

theorem Checked.raw (e : Loaded l a) {log} (h : Checked a z log t) (ret : Returned a t) :
    rawReturn a z t :=
  ⟨(h.forced e).forget,congrArg some ret.pc⟩

theorem Checked.unique (e : Loaded l a) {log} (h : Checked a z log t) (ret : Returned a t)
    (run : rawReturn a z u) : t = u :=
  (h.forced e).forced_unique run.1 (terminal e (h.raw e ret).2) (terminal e run.2)

end Quic.DiscardSpace.Machine.X86_64
