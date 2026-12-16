import Proofs.QuicRecordGoneX86Forced
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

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


theorem PrefixRun.forced (e : Loaded l a) {log} (h : PrefixRun a z log t) :
    Path (Forced (stepAt a z)) a.initial t := by
  cases h with
  | direct path => exact path.steps.forced e z
  | counted lead site run tail =>
    have child := forced_at e site run.raw (fun _ other => spaceRaw_unique run.raw other)
    exact (lead.steps.forced e z).append (.next child (tail.steps.forced e z))

theorem FrameRun.forced (e : Loaded l a) {log} (h : FrameRun a z s log t) :
    Path (Forced (stepAt a z)) s t := by
  cases h with
  | ack lead site run tail =>
    have child := forced_at e site run.raw (fun _ other => run.unique other)
    exact (lead.steps.forced e z).append (.next child (tail.steps.forced e z))
  | loss lead site run tail =>
    have child := forced_at e site run.raw (fun _ other => run.unique other)
    exact (lead.steps.forced e z).append (.next child (tail.steps.forced e z))

theorem Loop.forced (e : Loaded l a) {logs} (h : Loop a z s logs t) :
    Path (Forced (stepAt a z)) s t := by
  induction h with
  | stop => exact .refl _
  | step run _ ih => exact (run.forced e).append ih

theorem Checked.forced (e : Loaded l a) {log} (h : Checked a z log t) :
    Path (Forced (stepAt a z)) a.initial t := by
  obtain ⟨_,_,lead,loop,tail⟩ := h
  exact (lead.forced e).append ((loop.forced e).append (tail.steps.forced e z))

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

end Quic.RecordGone.X86_64
