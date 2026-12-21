import Proofs.QuicOnAckRISCV64RecoveryPublic
import Proofs.QuicOnAckPostScan
import Proofs.QuicOnAckRISCV64Unwind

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


structure Code (a : Invocation) where
  space : SpaceImage a
  record : RecordImage a
  gone : GoneImage a
  sample : SampleImage a
  detect : DetectImage a
  growth : GrowthImage a
  tidy : TidyEnv a
  timer : TimerAccess a

def PostShown (a : Invocation) (q : Request) (r : Ring) (n : Nat) (x : DetectLoss.Expected.Input)
    (f : Address) (z : Evidence) (u : Bytes) (es : Trace) : Prop :=
  if z.flags = 0 then es = (duplicateLog a).map Observation.step else
  let choice := timing z (receivedAt a.b u)
  let t := measured a.b q z u
  ∃ log calls timer, TimingSeen a.b u (delayOf q) choice log ∧
    es = (timingTrace (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))) a q choice log ++ calls) ++ rearmLog a timer ∧
    if z.flags &&& 1 = 0 then calls = (detectGateLog a.b).map Observation.step ∧ TimerEventsFor a t timer
    else ∃ w, Detected a.b x t w ∧ RecoveryShown a x r n f t w calls ∧
      TimerEventsFor a (validated a.b r n f w) timer

def Complete (a : Invocation) (t : RAMMachine) (out : Bytes) : Prop :=
  restores a t ∧ HasWord t 10 0 ∧
    ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v → (bytes a t) v.toNat = out v.toNat

theorem postRun (e : Loaded l a) (code : Code a) (y : GoneEnv a) (env : DetectEnv a)
    (h : Sweep l a q k m u z s 456) (ok : hasStamp z)
    (key : q.space = k.value) (node : NodeTable a.b u) (view : RingView a.b u ring count)
    (store : PostStorage .linuxRV a.b q ring x z u) :
    ∃ es out t, Route engine .linuxRV a.b (children a y env) es s t ∧
      PostScan a.b q ring count x (snapshot a.b m) z u out ∧
      PostShown a q ring count x (snapshot a.b m) z u es ∧
      cost charge es ≤ 520 + recoveryLimit .linuxRV a.b x count ∧ Complete a t out := by
  unfold PostScan PostShown
  by_cases zero : z.flags = 0
  · simp only [if_pos zero]
    obtain ⟨t,last,done⟩ := duplicate e h zero (children a y env)
    refine ⟨_,u,t,last,rfl,rfl,?_,done⟩
    erw [costSteps]
    simp [duplicateLog,anyEvidenceLog,endLog,successLog,restoreLog]
    omega
  simp only [if_neg zero]
  obtain ⟨log,t,first,next,seen⟩ := samplePath e code.sample y (detectChildren env (growthChildren a (tidyChildren a (timerChildren a)))) h zero ok
  have limit := timingBound ((show (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents))) → Nat from (Sum.elim DetectLoss.Machine.RISCV64.count (Sum.elim List.length (Sum.elim List.length (List.length (α := TimerEvent))))))) a q seen
  by_cases short : z.flags &&& 1 = 0
  · obtain ⟨j,check,ready⟩ := detectGate e next
    rw [if_pos short] at ready
    obtain ⟨timer,last,route,observed,bound,done⟩ := rearm e y env code.timer ready.late
    have gate : Route engine .linuxRV a.b (children a y env) ((detectGateLog a.b).map Observation.step) t j :=
      .block check (detectGateScope e)
    have small : cost charge ((detectGateLog a.b).map Observation.step) ≤ 4 := by rw [costSteps];simp [detectGateLog]
    simp only [if_pos short]
    refine ⟨_,_,last,(first.append gate).append route,rfl,⟨log,_,timer,seen,rfl,rfl,observed⟩,?_,done⟩
    refine Nat.le_trans (costPair (costPair limit small) (rearmCost a timer bound)) ?_
    omega
  obtain ⟨headValid,space,⟨data⟩⟩ := store short
  have kept := (timing z (receivedAt a.b u)).preserve e.geometry (delayOf q) node view
  obtain ⟨calls,w,_,j,mid,ready,effect,visible,costMid⟩ :=
    recover e code.space code.record code.detect code.growth code.tidy y env
      kept.1 key space data kept.2 headValid next short
  obtain ⟨timer,last,route,observed,bound,done⟩ := rearm e y env code.timer ready
  simp only [if_neg short]
  refine ⟨_,_,last,(first.append mid).append route,⟨w,effect,rfl⟩,
    ⟨log,calls,timer,seen,rfl,w,effect,visible,observed⟩,?_,done⟩
  refine Nat.le_trans (costPair (costPair limit costMid) (rearmCost a timer bound)) ?_
  omega

end Quic.OnAck.RISCV64
