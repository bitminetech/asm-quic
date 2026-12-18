import Proofs.QuicPeerStreamRISCV64Scope
import Proofs.QuicPeerStreamIteration

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

def trial (a : Invocation) (choice : Option Nat) : List Observation :=
  (((numberLog a.b).map Observation.step ++ (stageArgsLog a.b).map Observation.step) ++
    (invokeLog a.b).map Observation.step) ++ [.create (createTrace a.b a.input.layout choice)]

def successSteps (a : Invocation) : List Observation :=
  ((statusLog a.b).map Observation.step ++ (bumpLog a.b a.input).map Observation.step) ++
    (repeatTestLog a.b).map Observation.step

def loopEvents (a : Invocation) : Plan → List Observation
  | .exhausted => trial a none ++
      ((statusLog a.b).map Observation.step ++ (exhaustedLog a.b).map Observation.step)
  | .last off => trial a (some off) ++ (successSteps a ++ (lastSlotLog a.b a.input).map Observation.step)
  | .more off next => trial a (some off) ++ (successSteps a ++ loopEvents a next)

theorem trial_run (e : Loaded load a) (grant : CreateLease a)
    (c : Cursor a m i s) (res : Supply a m i) :
    ∃ t, Route engine .linuxRV a.b (children a)
      (trial a (StreamNew.selected a.input.layout res.model)) s t ∧
      cost (trial a (StreamNew.selected a.input.layout res.model)) ≤
        StreamNew.Registered.fuel a.input.layout + 10 ∧
      Resumed a i t ∧
      HasWord t 10 (StreamNew.status a.input.layout res.model) ∧
      Agree a.b.extent (view (bytes a t) a.b.state)
        (StreamNew.result a.input.layout res.model (encode a.input.layout (initiator a.input) i)) := by
  obtain ⟨u,r1,h1,pc1,b1,l1,i1,id⟩ := number e c res.ok
  obtain ⟨v,r2,h2⟩ := stageArgs e h1 pc1 b1 l1 i1 id
  obtain ⟨w,r3,h3⟩ := invoke e h2
  obtain ⟨t,done⟩ := child_run grant e h3 res
  obtain ⟨path,bound⟩ := child_route grant e h3 res done
  refine ⟨t,((Route.block r1 (numberLogScope e) |>.append
    (.block r2 (stageArgsLogScope e))).append (.block r3 (invokeLogScope e))).append path,?_,
    child_control grant e h3 res done,child_outcome grant e h3 res done⟩
  simp only [trial,cost_append,cost_steps,cost_one,Observation.cost,
    numberLog,stageArgsLog,invokeLog,List.length_cons,List.length_nil]
  omega

theorem capacity_run (e : Loaded load a) (c : Resumed a i s)
    (status : HasWord s 10 (1)) :
    ∃ t, Route engine .linuxRV a.b (children a)
      ((statusLog a.b).map Observation.step ++ (exhaustedLog a.b).map Observation.step) s t ∧
      Publish a (bytes a s) t 1 0 := by
  obtain ⟨u,r,h,pc,_⟩ := full e c status
  obtain ⟨t,q,done⟩ := exhausted e h pc
  exact ⟨t,.append (.block r (statusLogScope e)) (.block q (exhaustedLogScope e)),done⟩

theorem success_run (e : Loaded load a) (c : Resumed a i s)
    (status : HasWord s 10 (0)) (ok : i < 2^60) {y : Bytes} {j : Nat}
    (same : Agree a.b.extent (view (bytes a s) a.b.state)
      (StreamNew.result a.input.layout y (encode a.input.layout (initiator a.input) i)))
    (pick : StreamNew.selected a.input.layout y = some (j * StreamAt.stride)) :
    ∃ t z, Route engine .linuxRV a.b (children a) (successSteps a) s t ∧
      Shifted a z t ∧
      t.regs.get? .PC = some (address (buffers a).entry (if i+1 ≤ ordinal a.input then 132 else 164)) ∧
      HasWord t 18 (BitVec.ofNat 64 (initiator a.input)) ∧ HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) ∧
      HasWord t 20 (BitVec.ofNat 64 (i+1)) ∧ HasWord t 10 (0) ∧
      Agree a.b.extent (view z a.b.state) (add a.input.layout y (initiator a.input) i j) := by
  obtain ⟨u,r,h,pc,b,l,n,z⟩ := created e c status
  obtain ⟨v,q,h',pc',b',l',n',z',store⟩ := bump e h pc b l n z
  obtain ⟨t,p,hp⟩ := repeatTest e h' pc' b' l' n' z' (by omega)
  obtain ⟨ctl,atV,bit,lim,cur,zero⟩ := hp
  refine ⟨t,_,.append (.append (.block r (statusLogScope e)) (.block q (bumpLogScope e)))
    (.block p (repeatTestLogScope e)),ctl,atV,bit,lim,cur,zero,?_⟩
  exact advanceModel a.input e.geometry ok (h.view.agree e.geometry |>.trans same) pick store

end Quic.PeerStream.RISCV64
