import Proofs.QuicPeerStreamX86Scope
import Proofs.QuicPeerStreamIteration

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i : Nat}

def trial (a : Invocation os) (choice : Option Nat) : List Observation :=
  (((numberLog a.b).map Observation.step ++ (stageArgsLog a.b os).map Observation.step) ++
    (invokeLog a.b).map Observation.step) ++ [.create (createTrace a.b a.input.layout choice os)]

def successSteps (a : Invocation os) : List Observation :=
  ((statusLog a.b).map Observation.step ++ (bumpLog a.b a.input).map Observation.step) ++
    (repeatTestLog a.b).map Observation.step

def loopEvents (a : Invocation os) : Plan → List Observation
  | .exhausted => trial a none ++
      ((statusLog a.b).map Observation.step ++ (exhaustedLog a.b).map Observation.step)
  | .last off => trial a (some off) ++ (successSteps a ++ (lastSlotLog a.b a.input).map Observation.step)
  | .more off next => trial a (some off) ++ (successSteps a ++ loopEvents a next)

theorem trial_run (e : Loaded load a) (grant : CreateLease a)
    (c : Cursor a m i s) (res : Supply a m i) :
    ∃ t, Route engine os.profile a.b (children a)
      (trial a (StreamNew.selected a.input.layout res.model)) s t ∧
      cost (trial a (StreamNew.selected a.input.layout res.model)) ≤
        StreamNew.Registered.fuel a.input.layout + 10 ∧
      Resumed a i t ∧
      t.regs.rax = StreamNew.status a.input.layout res.model ∧
      Agree a.b.extent (view (bytes t.mem) a.b.state)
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
    (status : s.regs.rax = 1) :
    ∃ t, Route engine os.profile a.b (children a)
      ((statusLog a.b).map Observation.step ++ (exhaustedLog a.b).map Observation.step) s t ∧
      Publish a (bytes s.mem) t 1 0 := by
  obtain ⟨u,r,h,pc,_⟩ := full e c status
  obtain ⟨t,q,done⟩ := exhausted e h pc
  exact ⟨t,.append (.block r (statusLogScope e)) (.block q (exhaustedLogScope e)),done⟩

theorem success_run (e : Loaded load a) (c : Resumed a i s)
    (status : s.regs.rax = 0) (ok : i < 2^60) {y : Bytes} {j : Nat}
    (same : Agree a.b.extent (view (bytes s.mem) a.b.state)
      (StreamNew.result a.input.layout y (encode a.input.layout (initiator a.input) i)))
    (pick : StreamNew.selected a.input.layout y = some (j * StreamAt.stride)) :
    ∃ t z, Route engine os.profile a.b (children a) (successSteps a) s t ∧
      Control a z t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if i+1 ≤ ordinal a.input then 140 else 190) ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧ t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧
      t.regs.r14 = BitVec.ofNat 64 (i+1) ∧ t.regs.rax = 0 ∧
      Agree a.b.extent (view z a.b.state) (add a.input.layout y (initiator a.input) i j) := by
  obtain ⟨u,r,h,pc,b,l,n,z⟩ := created e c status
  obtain ⟨v,q,h',pc',b',l',n',z',store⟩ := bump e h pc b l n z
  obtain ⟨t,p,hp⟩ := repeatTest e h' pc' b' l' n' z' (by omega)
  obtain ⟨ctl,atV,bit,lim,cur,zero⟩ := hp
  refine ⟨t,_,.append (.append (.block r (statusLogScope e)) (.block q (bumpLogScope e)))
    (.block p (repeatTestLogScope e)),ctl,atV,bit,lim,cur,zero,?_⟩
  exact advanceModel a.input e.geometry ok (h.view.agree e.geometry |>.trans same) pick store

end Quic.PeerStream.X86_64
