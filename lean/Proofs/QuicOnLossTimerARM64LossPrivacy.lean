import Proofs.QuicOnLossTimerARM64Public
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
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {d : Invocation os} {z : Environment a} {w : Environment d}
  (ctrl : Control a.b d.b (original a) (original d))

open Quic.DetectLoss.Registered (Ring)
open Quic.DetectLoss.Expected (Input)
variable {x y : Input} {r v : Ring} {m n : Bytes}
  {de df : DetectLog} {te tf : TimerEvents}

theorem detect_eq {other : Load os.profile} (e : Loaded load a) (g : Loaded other d)
    (left : DetectTrace z.detect q x r de) (right : DetectTrace w.detect q y v df)
    (pub : LossPublic os.profile a.b d.b (original a) (original d) x y r v) : de = df := by
  obtain ⟨s,b,_,start,report⟩ := left
  obtain ⟨t,c,_,begin',run⟩ := right
  apply report.sameTrace run
  apply pub.detectorInputs
  · refine ⟨report.context.storage,report.context.config,report.context.ring,report.context.connection,?_⟩
    change RecordGone.Same a.b.extent (nodeData a.b (bytes b.initial.mem)) (nodeData a.b (original a))
    rw [report.context.initial]
    exact start.args.view.region e.geometry.state (.inr rfl)
  · refine ⟨run.context.storage,run.context.config,run.context.ring,run.context.connection,?_⟩
    change RecordGone.Same d.b.extent (nodeData d.b (bytes c.initial.mem)) (nodeData d.b (original d))
    rw [run.context.initial]
    exact begin'.args.view.region g.geometry.state (.inr rfl)

include ctrl in
theorem trim_eq (left : afterDetection a.b (original a) x r m)
    (right : afterDetection d.b (original d) y v n)
    (pub : LossPublic os.profile a.b d.b (original a) (original d) x y r v) :
    tidyTrace a.b r x.occupied.length m os.profile = tidyTrace d.b v y.occupied.length n os.profile := by
  have scan := tidyScanEq (a.b.child .tidy) (infoWord a.b r)
    _ _ _ _ x.occupied.length left.2.first (pub.live m n left right)
  unfold tidyTrace
  dsimp only
  rw [scan]
  have addr : infoWord d.b r = infoWord d.b v := by
    funext j
    simp only [infoWord,recordBase,pub.base]
  simp only [addr,pub.capacity,pub.head,pub.number,ctrl.buffers]

end Quic.OnLossTimer.ARM64
