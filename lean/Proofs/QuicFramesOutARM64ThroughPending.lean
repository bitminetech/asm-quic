import Proofs.QuicFramesOutARM64PendingTest
import Proofs.QuicFramesOutAckDecision
import Proofs.QuicFramesOutCost

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


noncomputable def pendingRoute (α : Type) (a : Invocation os) :
    List (Observation (Sum PendingLog α)) :=
  (((pendingSetupLog os.profile a.b).map Observation.step ++ [.step (callEvent a.b .pending)]) ++
    [.nested .pending (.inl (queryTrace a))]) ++ (queryTestLog os.profile a.b).map Observation.step

theorem throughPending (e : Loaded l a) (z : PendingImage a) (rest : Children Arm64.State)
    (h : Opened a s 140) :
    ∃ t, Route engine os.profile a.b (pendingChildren a rest) (pendingRoute rest.Log a) s t ∧
      Opened a t (if queryFlag a.b then 176 else 564) := by
  obtain ⟨u,first,child,v,act,rfl⟩ := enterPending e (pendingChildren a rest) h
  obtain ⟨w,call,done⟩ := child.run e z rest
  have back := pendingBack act e child done
  obtain ⟨t,test,mem,go⟩ := queryTest e back.1 done.value
  simp only [queryZero] at go
  refine ⟨t,.append (.append first call) (.block test (queryTestScope e)),back.next mem ?_⟩
  cases flag : queryFlag a.b <;> simpa [flag] using go

noncomputable def decisionTrace (α : Type) (a : Invocation os) :
    List (Observation (Sum PendingLog α)) :=
  if ackPlan a.b = .query then (ackPrefix a).map Observation.step ++ pendingRoute α a
  else (ackPrefix a).map Observation.step

theorem decideAck (e : Loaded l a) (z : PendingImage a) (rest : Children Arm64.State)
    (phase : a.b.phase ≠ 3) :
    ∃ t, Route engine os.profile a.b (pendingChildren a rest) (decisionTrace rest.Log a) a.initial t ∧
      Opened a t (if wantsAck a.b then 176 else 564) := by
  obtain ⟨u,path,h⟩ := enterAck e (pendingChildren a rest) phase
  unfold decisionTrace wantsAck
  cases plan : ackPlan a.b <;> rw [plan] at h
  · exact ⟨u,path,h⟩
  · exact ⟨u,path,h⟩
  · obtain ⟨t,route,step⟩ := throughPending e z rest h
    exact ⟨t,.append path route,step⟩

theorem decisionBound {α : Type} (charge : α → Nat) (a : Invocation os) :
    cost (pendingCharge charge) (decisionTrace α a) ≤ 32*a.b.slots.length + 96 := by
  have beg := ackPrefixBound a
  have arg : (pendingSetupLog os.profile a.b).length ≤ 8 := Nat.le_of_ble_eq_true rfl
  have branch : (queryTestLog os.profile a.b).length = 2 := rfl
  have edge : cost (pendingCharge charge) [.step (callEvent a.b .pending)] = 1 := rfl
  have child : cost (pendingCharge charge) [.nested .pending (.inl (queryTrace a))] =
      (queryTrace a).length := rfl
  have bound := queryBound a
  unfold decisionTrace
  split <;> simp only [pendingRoute,costAppend,costSteps,edge,child] <;> omega

def streamSchedule (a : Invocation os) := a.b.slots.map (pendingSlot a.b (a.initial.mem.read64))

theorem decisionEqual (α : Type) {d : Invocation os} (same : a.b = d.b)
    (metadata : streamSchedule a = streamSchedule d) :
    decisionTrace α a = decisionTrace α d := by
  have child : queryTrace a = queryTrace d := by
    unfold queryTrace pendingKey
    unfold streamSchedule at metadata
    rw [metadata,same]
  unfold decisionTrace pendingRoute
  rw [ackPrefixEqual same,child,same]

end Quic.FramesOut.ARM64
