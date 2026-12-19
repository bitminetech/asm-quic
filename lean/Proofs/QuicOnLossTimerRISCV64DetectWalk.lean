import Proofs.QuicOnLossTimerRISCV64DetectBack
import Proofs.QuicOnLossTimerDetectorSource
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.RISCV64.Invocation} {es : DetectLog}


variable {c : Children RAMMachine} {pack : DetectLog → c.Log}

structure SupportsDetect (a : Invocation) (z : DetectEnv a) (c : Children RAMMachine)
    (pack : DetectLog → c.Log) : Prop where
  raw : ∀ s t, c.run .detect s t ↔ detectRaw z s t
  witnessed : ∀ s es t, DetectRun z s es t → c.witness .detect s t (pack es)

def DetectTrace (z : DetectEnv a) (q : Space) (x : DetectLoss.Expected.Input) (r : Ring)
    (es : DetectLog) : Prop :=
  ∃ s b t, DetectStart a q s ∧ Detection z x r s b es t

def detectLog (pack : DetectLog → c.Log) (p : Buffers) (es : DetectLog) :=
  (detectSendLog p).map Observation.step ++ [.nested .detect (pack es)]

theorem callDetector (e : Loaded load a) (z : DetectEnv a) (links : SupportsDetect a z c pack)
    (data : LossInput .linuxRV a.b q x r (original a))
     (kept : AcrossScan a.initial s)(h : Scan a s 76 3 (some q)) :
    ∃ es t, DetectTrace z q x r es ∧ Walk a c (detectLog (c := c) pack a.b es) s t ∧
      Detected a t r x.occupied.length ∧
      DetectLoss.Registered.Effect a.b.extent a.b.conn x (nodeData a.b (original a)) (nodeData a.b (bytes a t)) := by
  obtain ⟨u,run,start,held⟩ := detectSend e kept h
  obtain ⟨b,es,t,report⟩ := start.execute e z data
  have pc : engine.pc u = some (a.b.child .detect) := start.pc
  have child : Walk a c [.nested .detect (pack es)] u t :=
    .call .detect pc ((links.raw _ _).mpr report.raw) (links.witnessed _ _ _ report.run)
      (fun _ other => report.run.unique ((links.raw _ _).mp other))
  exact ⟨es,t,⟨u,b,t,start,report⟩,(tracked run (detectSendScope e)).append child,
    report.back e start held data,report.effect.source (start.args.view.region e.geometry.state (.inr rfl))⟩

end Quic.OnLossTimer.RISCV64
