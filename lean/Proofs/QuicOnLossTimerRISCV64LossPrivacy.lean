import Proofs.QuicOnLossTimerRISCV64Public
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {d : Invocation} {z : Environment a} {w : Environment d}
  (ctrl : Control a.b d.b (original a) (original d))

open Quic.DetectLoss.Registered (Ring)
open Quic.DetectLoss.Expected (Input)
variable {x y : Input} {r v : Ring} {m n : Bytes}
  {de df : DetectLog} {te tf : TimerEvents}

theorem detect_eq {other : Load .linuxRV} (e : Loaded load a) (g : Loaded other d)
    (left : DetectTrace z.detect q x r de) (right : DetectTrace w.detect q y v df)
    (pub : LossPublic .linuxRV a.b d.b (original a) (original d) x y r v) : de = df := by
  obtain ⟨s,b,_,start,report⟩ := left
  obtain ⟨t,c,_,begin',run⟩ := right
  apply report.sameTrace run
  apply pub.detectorInputs
  · refine ⟨report.context.storage,report.context.config,report.context.ring,report.context.connection,?_⟩
    change RecordGone.Same a.b.extent (nodeData a.b (mappedBytesView b.physical b.initial)) (nodeData a.b (original a))
    rw [report.context.initial,report.context.physical]
    exact start.args.view.region e.geometry.state (.inr rfl)
  · refine ⟨run.context.storage,run.context.config,run.context.ring,run.context.connection,?_⟩
    change RecordGone.Same d.b.extent (nodeData d.b (mappedBytesView c.physical c.initial)) (nodeData d.b (original d))
    rw [run.context.initial,run.context.physical]
    exact begin'.args.view.region g.geometry.state (.inr rfl)

include ctrl in
theorem trim_eq (left : afterDetection a.b (original a) x r m)
    (right : afterDetection d.b (original d) y v n)
    (pub : LossPublic .linuxRV a.b d.b (original a) (original d) x y r v) :
    tidyTrace a.b r x.occupied.length m .linuxRV = tidyTrace d.b v y.occupied.length n .linuxRV := by
  have scan := tidyScanEq (a.b.child .tidy) (recordBase a.b r)
    _ _ _ _ x.occupied.length left.2.first (pub.live m n left right)
  unfold tidyTrace
  dsimp only
  rw [scan]
  simp only [recordBase,pub.base,pub.capacity,pub.head,pub.number,ctrl.buffers]

end Quic.OnLossTimer.RISCV64
