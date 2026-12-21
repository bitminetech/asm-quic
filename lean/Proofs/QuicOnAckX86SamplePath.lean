import Proofs.QuicOnAckTiming
import Proofs.QuicOnAckX86ThroughSample

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}

def timingTrace (α : Type) (a : Invocation os) (q : Request) (choice : Timing)
    (log : SampleLog) : SampleTrace α :=
  (anyEvidenceLog os.profile a.b).map Observation.step ++
  (sampleGateLog os.profile a.b).map Observation.step ++
  match choice with
  | .skip => []
  | .unset => (clockCheckLog a.b).map Observation.step
  | .reversed => (clockCheckLog a.b).map Observation.step ++
    (orderedCheckLog os.profile a.b).map Observation.step
  | .sample _ =>
    (clockCheckLog a.b).map Observation.step ++
    (orderedCheckLog os.profile a.b).map Observation.step ++
    (placeLatestLog os.profile a.b).map Observation.step ++
    (delayLog a q).map Observation.step ++
    (prepareSampleLog os.profile a.b).map Observation.step ++ sampleRoute α a log

def TimingSeen (os : OS) (b : Buffers) (m : Bytes) (delay : Address) (choice : Timing) (log : SampleLog) :=
  match choice with
  | .sample v => SampleShown os b (sampleInput b m v delay) log ∧ log.length ≤ 56
  | _ => log = []

theorem samplePath (e : Loaded l a) (code : SampleImage a) (y : GoneEnv a) (rest : Children Cpu)
    (h : Sweep a q k m u z s 559) (new : z.flags ≠ 0) (ok : hasStamp z) :
    let choice := timing z (receivedAt a.b u)
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a rest))))
      (timingTrace rest.Log a q choice log) s t ∧
      Sweep a q k m (choice.apply a.b u (ackDelay q)) z t 651 ∧
      TimingSeen os a.b u (ackDelay q) choice log := by
  obtain ⟨s1,anyEvidencePath,h1⟩ := anyEvidence e h
  rw [if_neg new] at h1
  obtain ⟨s2,sampleGatePath,h2⟩ := sampleGate e h1
  dsimp only [timing]
  by_cases missed : z.flags &&& 6 ≠ 6
  · rw [if_pos missed] at h2 ⊢
    refine ⟨[],s2,?_,h2,rfl⟩
    simp only [timingTrace,List.append_assoc,List.append_nil]
    exact (Route.append (Route.block anyEvidencePath (anyEvidenceScope e)) (Route.block sampleGatePath (sampleGateScope e)))
  rw [if_neg missed] at h2 ⊢
  obtain ⟨stamp,found⟩ := stampSet ok (Classical.byContradiction missed)
  obtain ⟨s3,clockCheckPath,h3,now⟩ := clockCheck e h2
  by_cases infinite : receivedAt a.b u = -1
  · rw [if_pos infinite] at h3 ⊢
    refine ⟨[],s3,?_,h3,rfl⟩
    simp only [timingTrace,List.append_assoc,List.append_nil]
    exact (Route.append (Route.block anyEvidencePath (anyEvidenceScope e))
      (Route.append (Route.block sampleGatePath (sampleGateScope e)) (Route.block clockCheckPath (clockCheckScope e))))
  rw [if_neg infinite] at h3 ⊢
  rw [found,show (some stamp).getD 0 = stamp from rfl]
  obtain ⟨s4,orderedCheckPath,h4,delta⟩ := orderedCheck e h3 now found
  by_cases earlier : (receivedAt a.b u).toNat < stamp.toNat
  · rw [if_pos earlier] at h4 ⊢
    refine ⟨[],s4,?_,h4,rfl⟩
    simp only [timingTrace,List.append_assoc,List.append_nil]
    exact (Route.append (Route.block anyEvidencePath (anyEvidenceScope e))
      (Route.append (Route.block sampleGatePath (sampleGateScope e))
      (Route.append (Route.block clockCheckPath (clockCheckScope e)) (Route.block orderedCheckPath (orderedCheckScope e)))))
  rw [if_neg earlier] at h4 ⊢
  obtain ⟨s5,placeLatestPath,h5⟩ := placeLatest e h4 delta
  obtain ⟨s6,delayPath,h6,due⟩ := chooseDelay e h5
  obtain ⟨s7,prepareSamplePath,act,bank,args⟩ := prepareSample e h6 due
  obtain ⟨log,t,run,back,shown,bound⟩ :=
    throughSample e code y rest act bank args
  refine ⟨log,t,?_,back,shown,bound⟩
  simp only [timingTrace,List.append_assoc,List.append_nil]
  exact (Route.append (Route.block anyEvidencePath (anyEvidenceScope e))
    (Route.append (Route.block sampleGatePath (sampleGateScope e))
    (Route.append (Route.block clockCheckPath (clockCheckScope e))
    (Route.append (Route.block orderedCheckPath (orderedCheckScope e))
    (Route.append (Route.block placeLatestPath (placeLatestScope e))
    (Route.append (Route.block delayPath (delayScope e q))
    (Route.append (Route.block prepareSamplePath (prepareSampleScope e)) run)))))))

end Quic.OnAck.X86_64
