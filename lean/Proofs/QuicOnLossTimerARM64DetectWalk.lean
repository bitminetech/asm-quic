import Proofs.QuicOnLossTimerARM64DetectBack
import Proofs.QuicOnLossTimerDetectorSource
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.ARM64.Invocation (detectOS os)} {es : DetectLog}


variable {c : Children State} {pack : DetectLog → c.Log}

structure SupportsDetect (a : Invocation os) (z : DetectEnv a) (c : Children State)
    (pack : DetectLog → c.Log) : Prop where
  raw : ∀ s t, c.run .detect s t ↔ detectRaw z s t
  witnessed : ∀ s es t, DetectRun z s es t → c.witness .detect s t (pack es)

def DetectTrace (z : DetectEnv a) (q : Space) (x : DetectLoss.Expected.Input) (r : Ring)
    (es : DetectLog) : Prop :=
  ∃ s b t, DetectStart a q s ∧ Detection z x r s b es t

def detectLog (pack : DetectLog → c.Log) (p : Buffers) (es : DetectLog) :=
  (detectSendLog p).map Observation.step ++ [.nested .detect (pack es)]

theorem callDetector (e : Loaded load a) (z : DetectEnv a) (links : SupportsDetect a z c pack)
    (data : LossInput os.profile a.b q x r (original a))
    (h : Scan a s 108 3 (some q)) :
    ∃ es t, DetectTrace z q x r es ∧ Walk a c (detectLog (c := c) pack a.b es) s t ∧
      Detected a t r x.occupied.length ∧
      DetectLoss.Registered.Effect a.b.extent a.b.conn x (nodeData a.b (original a)) (nodeData a.b (bytes t.mem)) := by
  obtain ⟨u,run,start,held⟩ := detectSend e h
  obtain ⟨b,es,t,report⟩ := start.execute e z data
  have pc : engine.pc u = some (a.b.child .detect) := congrArg some start.pc
  have child : Walk a c [.nested .detect (pack es)] u t :=
    .call .detect pc ((links.raw _ _).mpr report.raw) (links.witnessed _ _ _ report.run)
      (fun _ other => report.run.unique ((links.raw _ _).mp other))
  exact ⟨es,t,⟨u,b,t,start,report⟩,(tracked run (detectSendScope e)).append child,
    report.back e start held data,report.effect.source (start.args.view.region e.geometry.state (.inr rfl))⟩

end Quic.OnLossTimer.ARM64
