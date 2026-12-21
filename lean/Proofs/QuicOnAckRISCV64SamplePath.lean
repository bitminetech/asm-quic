import Proofs.QuicOnAckTiming
import Proofs.QuicOnAckRISCV64ThroughSample

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}

def timingTrace (α : Type) (a : Invocation) (q : Request) (choice : Timing)
    (log : SampleLog) : SampleTrace α :=
  (anyEvidenceLog a.b).map Observation.step ++
  (sampleGateLog a.b).map Observation.step ++
  match choice with
  | .skip => []
  | .unset => (clockCheckLog a.b).map Observation.step
  | .reversed => (clockCheckLog a.b).map Observation.step ++
    (orderedCheckLog a.b).map Observation.step
  | .sample _ =>
    (clockCheckLog a.b).map Observation.step ++
    (orderedCheckLog a.b).map Observation.step ++
    (placeLatestLog a.b).map Observation.step ++
    (delayLog a q).map Observation.step ++
    (prepareSampleLog a.b).map Observation.step ++ sampleRoute α a log

def TimingSeen (b : Buffers) (m : Bytes) (delay : Address) (choice : Timing) (log : SampleLog) :=
  match choice with
  | .sample v => SampleShown b (sampleInput b m v delay) log ∧ log.length ≤ 56
  | _ => log = []

theorem samplePath (e : Loaded l a) (code : SampleImage a) (y : GoneEnv a) (rest : Children RAMMachine)
    (h : Sweep l a q k m u z s 456) (new : z.flags ≠ 0) (ok : hasStamp z) :
    let choice := timing z (receivedAt a.b u)
    ∃ log t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a rest))))
      (timingTrace rest.Log a q choice log) s t ∧
      Sweep l a q k m (choice.apply a.b u (ackDelay q)) z t 518 ∧
      TimingSeen a.b u (ackDelay q) choice log := by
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
  obtain ⟨s4,orderedCheckPath,h4,delta,sent⟩ := orderedCheck e h3 now found
  by_cases earlier : (receivedAt a.b u).toNat < stamp.toNat
  · rw [if_pos earlier] at h4 ⊢
    refine ⟨[],s4,?_,h4,rfl⟩
    simp only [timingTrace,List.append_assoc,List.append_nil]
    exact (Route.append (Route.block anyEvidencePath (anyEvidenceScope e))
      (Route.append (Route.block sampleGatePath (sampleGateScope e))
      (Route.append (Route.block clockCheckPath (clockCheckScope e)) (Route.block orderedCheckPath (orderedCheckScope e)))))
  rw [if_neg earlier] at h4 ⊢
  obtain ⟨s5,placeLatestPath,h5⟩ := placeLatest e h4 delta sent
  obtain ⟨s6,delayPath,h6,due⟩ := chooseDelay e h5
  obtain ⟨s7,prepareSamplePath,act,bank,args,batch,selected⟩ := prepareSample e h6 due
  obtain ⟨log,t,run,back,shown,bound⟩ :=
    throughSample e code y rest act bank args batch selected
  refine ⟨log,t,?_,back,shown,bound⟩
  simp only [timingTrace,List.append_assoc,List.append_nil]
  exact (Route.append (Route.block anyEvidencePath (anyEvidenceScope e))
    (Route.append (Route.block sampleGatePath (sampleGateScope e))
    (Route.append (Route.block clockCheckPath (clockCheckScope e))
    (Route.append (Route.block orderedCheckPath (orderedCheckScope e))
    (Route.append (Route.block placeLatestPath (placeLatestScope e))
    (Route.append (Route.block delayPath (delayScope e q))
    (Route.append (Route.block prepareSamplePath (prepareSampleScope e)) run)))))))

end Quic.OnAck.RISCV64
