import Proofs.QuicStreamFrameCompleted
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Report

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open MayElicit.Contract (Observations)

abbrev Complete (a : Invocation os) (c : Children Arm64.State) :=
  Completed engine os.profile a.b c (fun s => bytes s.mem) (restores a)
    (fun s v => reg s 0 = v) a.initial

def admissionLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) :
    List (Observation (Sum Observations α)) :=
  ((firstEvent b :: (gatePrefix p b ++ [callEvent b .gate])).map Observation.step ++
    [.nested .admission (.inl (gateTrace p b ring))]) ++ (checkLog p b).map Observation.step

theorem admissionPath (e : Loaded l a) (z : GateImage a ring) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
        (admissionLog rest.Log os.profile a.b ring) a.initial t ∧
      Active a t (if admitted a.b.q then 108 else 468) ∧
      (gateTrace os.profile a.b ring).length = MayElicit.Resources.steps os.profile := by
  obtain ⟨u,head,⟨v,live,done⟩,len⟩ := throughGate e z rest
  obtain ⟨t,branch,h⟩ := checkGate e (gateExit e live done)
  exact ⟨t,head.append (.block branch (checkScope e)),h,len⟩

theorem admissionCost (b : Buffers) {α : Type} (charge : α → Nat)
    (len : (gateTrace os.profile b ring).length = MayElicit.Resources.steps os.profile) :
    cost (gateCharge charge) (admissionLog α os.profile b ring) ≤ 92 := by
  rw [admissionLog,costAppend,costAppend,costSteps,costSteps,costGate,len]
  cases os <;> exact Nat.le_of_ble_eq_true rfl

def deferredLog {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (blockedLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem deferredCost {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (deferredLog p b pre) ≤ cost charge pre + 20 := by
  rw [deferredLog,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishDeferred (e : Loaded l a) {c : Children Arm64.State} {pre : List (Observation c.Log)}
    (head : Route engine os.profile a.b c pre a.initial s)
    (h : Active a s 468)
    (choice : answer a.b (bytes a.initial.mem) = .deferred) :
    ∃ t, Complete a c (deferredLog os.profile a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := deferExit e c h.exitAt h.report
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same]
    exact h.bank.deferred e.geometry mem

theorem admissionDeferred (e : Loaded l a) (z : GateImage a ring)
    (rest : Children Arm64.State) (charge : rest.Log → Nat) (blocked : admitted a.b.q = false) :
    let log := deferredLog os.profile a.b (admissionLog rest.Log os.profile a.b ring)
    ∃ t, Complete a (gateChildren a ring rest) log t ∧ cost (gateCharge charge) log ≤ 112 := by
  obtain ⟨s,path,h,len⟩ := admissionPath e z rest
  simp only [blocked,Bool.false_eq_true,if_false] at h
  obtain ⟨t,ok⟩ := finishDeferred e path h (blockedAnswer _ blocked)
  exact ⟨t,ok,Nat.le_trans (deferredCost os.profile a.b _ _) (Nat.add_le_add_right (admissionCost a.b charge len) 20)⟩

end Quic.StreamFrame.ARM64
