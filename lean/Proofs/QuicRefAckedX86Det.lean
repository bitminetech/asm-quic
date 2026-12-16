import Proofs.QuicRefAckedX86Forced
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : Cpu}


theorem Lookup.forced (e : Loaded l a) {fs} (h : Lookup a z s fs t) :
    Path (Forced (stepAt a z)) s t :=
  Path.single (forced_at e h.site h.run.raw fun _ other => findRaw_unique h.run.raw other)

theorem Checked.forced (e : Loaded l a) {log} (h : Checked a z log t) :
    Path (Forced (stepAt a z)) a.initial t := by
  cases h with
  | ignored path => exact path.steps.forced e z
  | stale lead call exit =>
    exact (lead.steps.forced e z).append ((call.forced e).append (exit.steps.forced e z))
  | reset lead call setup site run exit =>
    have child := forced_at e site run.raw (fun _ other => markRaw_unique run.raw other)
    exact (lead.steps.forced e z).append ((call.forced e).append
      ((setup.steps.forced e z).append (.next child (exit.steps.forced e z))))
  | stream lead call setup site run exit =>
    have child := forced_at e site run.raw (fun _ other => streamRaw_unique run other)
    exact (lead.steps.forced e z).append ((call.forced e).append
      ((setup.steps.forced e z).append (.next child (exit.steps.forced e z))))

theorem terminal (e : Loaded l a) (pc : pcOf s = some (buffers a).ret) (t : Cpu) :
    ¬ stepAt a z s t := by
  rintro ⟨k,loc,_⟩
  unfold place at loc
  rw [pc] at loc
  have ret : (buffers a).ret = continuation l := by
    exact e.returning
  exact (bound_calls e z.calls).terminal e.incoming.2.1 ret e.geometry.returns k loc

theorem Checked.raw (e : Loaded l a) {log} (h : Checked a z log t) (ret : Returned a t) :
    rawReturn a z t :=
  ⟨(h.forced e).forget,congrArg some ret.pc⟩

theorem Checked.unique (e : Loaded l a) {log} (h : Checked a z log t) (ret : Returned a t)
    (run : rawReturn a z u) : t = u :=
  (h.forced e).forced_unique run.1 (terminal e (h.raw e ret).2) (terminal e run.2)

end Quic.RefAcked.X86_64
