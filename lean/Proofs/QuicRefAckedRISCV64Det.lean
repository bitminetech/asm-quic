import Proofs.QuicRefAckedRISCV64Forced
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : RAMMachine}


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

theorem terminal (e : Loaded l a) (pc : pcOf s = some (buffers a).ret) (t : RAMMachine) :
    ¬ stepAt a z s t := by
  rintro ⟨k,loc,_⟩
  unfold place at loc
  rw [pc] at loc
  have ret : (buffers a).ret = continuation l := by
    change reg a.initial .x1 = _
    rw [reg,e.returning];rfl
  exact (bound_calls e z.calls).terminal e.incoming.2.1 ret e.geometry.returns k loc

theorem Checked.raw (e : Loaded l a) {log} (h : Checked a z log t) (ret : Returned a t) :
    rawReturn a z t :=
  ⟨(h.forced e).forget,ret.pc⟩

theorem Checked.unique (e : Loaded l a) {log} (h : Checked a z log t) (ret : Returned a t)
    (run : rawReturn a z u) : t = u :=
  (h.forced e).forced_unique run.1 (terminal e (h.raw e ret).2) (terminal e run.2)

end Quic.RefAcked.RISCV64
