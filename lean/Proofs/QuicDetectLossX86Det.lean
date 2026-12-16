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
import Proofs.QuicDetectLossX86Forced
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

theorem Walk.forced (e : Loaded l a) {log} (h : Walk a z s log t) :
    Path (Forced (stepAt a z)) s t := by
  induction h with
  | stop => exact .refl _
  | join _ _ first rest => exact first.append rest
  | block segment => exact segment.steps.forced e z
  | space site run =>
    exact .next (forced_at e site run.raw (fun _ other => spaceRaw_unique run.raw other)) (.refl _)
  | record site run =>
    exact .next (forced_at e site run.raw (fun _ other => recordRaw_unique run.raw other)) (.refl _)
  | retire site run =>
    exact .next (forced_at e site run.raw (fun _ other => run.unique other)) (.refl _)
  | congestion site run =>
    exact .next (forced_at e site run.raw (fun _ other => ccRaw_unique run.raw other)) (.refl _)
  | persistent site run =>
    exact .next (forced_at e site run.raw (fun _ other => pcRaw_unique run.raw other)) (.refl _)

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

end Quic.DetectLoss.Machine.X86_64
