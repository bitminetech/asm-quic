import Proofs.QuicOnLossTimerARM64DetectUnique
import Proofs.QuicDetectLossARM64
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


theorem DetectStart.admitted (h : DetectStart a q s) (e : Loaded load a) (z : DetectEnv a)
    (c : DetectorCall a s x r b) :
    DetectLoss.Machine.ARM64.Ready (detectLoad a) b (z.grant c.toDetectContext h.stable).deploy := by
  let g := z.grant c.toDetectContext h.stable
  exact ⟨h.loaded e z c.toDetectContext,c.heap,g.space,g.lookup,g.pc,g.image,g.cc⟩

structure Detection (z : DetectEnv a) (x : DetectLoss.Expected.Input) (r : Ring)
    (s : State) (b : DetectLoss.Machine.ARM64.Invocation (detectOS os)) (es : DetectLog) (t : State) : Prop where
  context : DetectorCall a s x r b
  stable : DetectStable a s
  ready : DetectLoss.Machine.ARM64.Ready (detectLoad a) b (z.grant context.toDetectContext stable).deploy
  completed : DetectLoss.Machine.ARM64.Completed b (z.grant context.toDetectContext stable).deploy es t

theorem DetectStart.execute (h : DetectStart a q s) (e : Loaded load a) (z : DetectEnv a)
    (data : LossInput os.profile a.b q x r (original a)) :
    ∃ b es t, Detection z x r s b es t := by
  obtain ⟨b,c⟩ := h.prepare e data
  have ready := h.admitted e z c
  obtain ⟨es,t,done⟩ := DetectLoss.Machine.ARM64.total ready
  exact ⟨b,es,t,c,h.stable,ready,done⟩

theorem Detection.run (d : Detection z x r s b es t) : DetectRun z s es t :=
  ⟨b,d.context.toDetectContext,d.stable,d.ready,
    d.completed.path.raw d.ready.loaded d.completed.abi,d.completed.path,d.completed.limit⟩

theorem Detection.raw (d : Detection z x r s b es t) : detectRaw z s t :=
  ⟨b,d.context.toDetectContext,d.stable,d.completed.path.raw d.ready.loaded d.completed.abi⟩

theorem Detection.effect (d : Detection z x r s b es t) :
    DetectLoss.Registered.Effect a.b.extent a.b.conn x (nodeData a.b (bytes s.mem)) (nodeData a.b (bytes t.mem)) := by
  have effect := d.completed.result
  unfold DetectLoss.Machine.ARM64.arena at effect
  rw [d.context.storage,d.context.connection,d.context.config,d.context.initial] at effect
  exact effect

theorem Detection.bound (d : Detection z x r s b es t) :
    DetectLoss.Machine.ARM64.count es ≤ DetectLoss.Registered.budget (detector os.profile a.b) x := by
  have lim := d.completed.limit
  rw [d.context.storage,d.context.config] at lim
  exact lim

theorem Detection.sameTrace {a' : Invocation os} {z' : DetectEnv a'} {y : DetectLoss.Expected.Input}
    {r' : Ring} {b' : DetectLoss.Machine.ARM64.Invocation (detectOS os)} {s' t' : State} {fs : DetectLog}
    (d : Detection z x r s b es t) (d' : Detection z' y r' s' b' fs t')
    (same : DetectLoss.Registered.Agrees os.profile b.input b'.input) : es = fs := by
  apply DetectLoss.Machine.ARM64.Completed.sameTrace _ d.ready.loaded d'.ready.loaded d.completed d'.completed
  cases os <;> exact same

end Quic.OnLossTimer.ARM64
