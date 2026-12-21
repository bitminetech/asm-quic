import Proofs.QuicOnAckARM64ThroughDetect
import Proofs.QuicOnAckARM64DetectGate
import Proofs.QuicOnAckARM64TimingBound
import Proofs.QuicOnAckTimingKeep


namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.DetectLoss.Registered (Ring)

def detectCharge {α : Type} (charge : α → Nat) :=
  sampleCharge (Sum.elim DetectLoss.Machine.ARM64.count charge)

def detectionTrace (α : Type) (a : Invocation os) (log : DetectLog) : DetectTrace α :=
  (detectGateLog a.b).map Observation.step ++
  (prepareDetectLog os.profile a.b).map Observation.step ++
  detectRoute α a log ++ (growthInitLog a.b).map Observation.step

theorem detectionBound {α : Type} (charge : α → Nat) (a : Invocation os) (log : DetectLog) :
    cost (detectCharge charge) (detectionTrace α a log) ≤ 16 + DetectLoss.Machine.ARM64.count log := by
  have call : cost (detectCharge charge) (detectRoute α a log) = 1 + DetectLoss.Machine.ARM64.count log := by
    change 1 + (DetectLoss.Machine.ARM64.count log + 0) = _
    rfl
  simp only [detectionTrace,costAppend,costSteps,call,detectGateLog,prepareDetectLog,growthInitLog,
    List.length_cons,List.length_nil]
  omega

theorem detectionPath (e : Loaded l a) (code : DetectImage a) (y : GoneEnv a)
    (env : DetectEnv a) (rest : Children Arm64.State)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence}
    {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input}
    (node : NodeTable a.b u) (key : q.space = k.value) (space : x.space = q.space.toNat)
    (data : DetectInput os.profile a.b x ring u) (view : RingView a.b u ring count)
    (h : Sweep a q k m u z s 616) (yes : z.flags &&& 1 ≠ 0) :
    ∃ log w t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      (detectionTrace rest.Log a log) s t ∧
      Indexed a q k m w z 0 t 644 ∧
      Detected a.b x u w ∧ RingView a.b w ring count ∧
      DetectShown os a.b x ring u log ∧
      DetectLoss.Machine.ARM64.count log ≤ DetectLoss.Registered.budget (detectBuffers os.profile a.b) x := by
  obtain ⟨s1,gate,h1⟩ := detectGate e h
  rw [if_neg yes] at h1
  obtain ⟨s2,prep,act,bank,stateArg,arg,batch,selected⟩ := prepareDetect e h1
  have valid : x.space ≤ 2 := by rw [space,key];cases k <;> decide
  obtain ⟨log,s3,run,back,effect,kept,shown,limit⟩ :=
    throughDetect e code y env rest node space valid data view act bank stateArg arg batch selected
  obtain ⟨t,init,step⟩ := growthInit e back
  exact ⟨log,_,t,(((Route.block gate (detectGateScope e)).append
    (.block prep (prepareDetectScope e))).append run).append (.block init (growthInitScope e)),
    step,effect,kept,shown,limit⟩

end Quic.OnAck.ARM64
