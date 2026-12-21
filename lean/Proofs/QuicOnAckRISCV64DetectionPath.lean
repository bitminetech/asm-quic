import Proofs.QuicOnAckRISCV64ThroughDetect
import Proofs.QuicOnAckRISCV64DetectGate
import Proofs.QuicOnAckRISCV64TimingBound
import Proofs.QuicOnAckTimingKeep


noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.DetectLoss.Registered (Ring)

def detectCharge {α : Type} (charge : α → Nat) :=
  sampleCharge (Sum.elim DetectLoss.Machine.RISCV64.count charge)

def detectionTrace (α : Type) (a : Invocation) (log : DetectLog) : DetectTrace α :=
  (detectGateLog a.b).map Observation.step ++
  (prepareDetectLog a.b).map Observation.step ++
  detectRoute α a log ++ (growthInitLog a.b).map Observation.step

theorem detectionBound {α : Type} (charge : α → Nat) (a : Invocation) (log : DetectLog) :
    cost (detectCharge charge) (detectionTrace α a log) ≤ 16 + DetectLoss.Machine.RISCV64.count log := by
  have call : cost (detectCharge charge) (detectRoute α a log) = 1 + DetectLoss.Machine.RISCV64.count log := by
    change 1 + (DetectLoss.Machine.RISCV64.count log + 0) = _
    rfl
  simp only [detectionTrace,costAppend,costSteps,call,detectGateLog,prepareDetectLog,growthInitLog,
    List.length_cons,List.length_nil]
  omega

theorem detectionPath (e : Loaded l a) (code : DetectImage a) (y : GoneEnv a)
    (env : DetectEnv a) (rest : Children RAMMachine)
    {q : Request} {k : SpaceID} {m u : Bytes} {z : Evidence}
    {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input}
    (node : NodeTable a.b u) (key : q.space = k.value) (space : x.space = q.space.toNat)
    (data : DetectInput .linuxRV a.b x ring u) (view : RingView a.b u ring count)
    (h : Sweep l a q k m u z s 518) (yes : z.flags &&& 1 ≠ 0) :
    ∃ log w origin t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env rest)))))
      (detectionTrace rest.Log a log) s t ∧
      Indexed (origin := origin) l a q k m w z 0 t 544 ∧
      Detected a.b x u w ∧ RingView a.b w ring count ∧
      DetectShown a.b x ring u log ∧
      DetectLoss.Machine.RISCV64.count log ≤ DetectLoss.Registered.budget (detectBuffers .linuxRV a.b) x := by
  obtain ⟨s1,gate,h1⟩ := detectGate e h
  rw [if_neg yes] at h1
  obtain ⟨s2,prep,act,bank,stateArg,arg,batch,selected⟩ := prepareDetect e h1
  have valid : x.space ≤ 2 := by rw [space,key];cases k <;> decide
  obtain ⟨log,s3,run,back,effect,kept,shown,limit⟩ :=
    throughDetect e code y env rest node space valid data view act bank stateArg arg batch selected
  obtain ⟨t,init,step⟩ := growthInit e back
  exact ⟨log,_,s3,t,(((Route.block gate (detectGateScope e)).append
    (.block prep (prepareDetectScope e))).append run).append (.block init (growthInitScope e)),
    step,effect,kept,shown,limit⟩

end Quic.OnAck.RISCV64
