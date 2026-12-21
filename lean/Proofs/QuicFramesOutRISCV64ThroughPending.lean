import Proofs.QuicFramesOutRISCV64PendingTest
import Proofs.QuicFramesOutAckDecision
import Proofs.QuicFramesOutCost

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


noncomputable def pendingRoute (α : Type) (a : Invocation) :
    List (Observation (Sum PendingLog α)) :=
  (((pendingSetupLog a.b).map Observation.step ++ [.step (callEvent a.b .pending)]) ++
    [.nested .pending (.inl (queryTrace a))]) ++ (queryTestLog a.b).map Observation.step

theorem throughPending (e : Loaded l a) (z : PendingImage a) (rest : Children RAMMachine)
    (h : Opened l a s 116) :
    ∃ t, Route engine .linuxRV a.b (pendingChildren a rest) (pendingRoute rest.Log a) s t ∧
      Opened l a t (if queryFlag a.b then 142 else 474) := by
  obtain ⟨u,first,child,v,act,rfl⟩ := enterPending e z (pendingChildren a rest) h
  obtain ⟨w,call,done⟩ := child.run e z rest
  have back := pendingBack act e z child done
  obtain ⟨t,test,mem,go⟩ := queryTest e back.1 done.value
  simp only [queryZero] at go
  refine ⟨t,.append (.append first call) (.block test (queryTestScope e)),back.next mem ?_⟩
  cases flag : queryFlag a.b <;> simpa [flag] using go

noncomputable def decisionTrace (α : Type) (a : Invocation) :
    List (Observation (Sum PendingLog α)) :=
  if ackPlan a.b = .query then (ackPrefix a).map Observation.step ++ pendingRoute α a
  else (ackPrefix a).map Observation.step

theorem decideAck (e : Loaded l a) (z : PendingImage a) (rest : Children RAMMachine)
    (phase : a.b.phase ≠ 3) :
    ∃ t, Route engine .linuxRV a.b (pendingChildren a rest) (decisionTrace rest.Log a) a.initial t ∧
      Opened l a t (if wantsAck a.b then 142 else 474) := by
  obtain ⟨u,path,h⟩ := enterAck e (pendingChildren a rest) phase
  unfold decisionTrace wantsAck
  cases plan : ackPlan a.b <;> rw [plan] at h
  · exact ⟨u,path,h⟩
  · exact ⟨u,path,h⟩
  · obtain ⟨t,route,step⟩ := throughPending e z rest h
    exact ⟨t,.append path route,step⟩

theorem decisionBound {α : Type} (charge : α → Nat) (a : Invocation) :
    cost (pendingCharge charge) (decisionTrace α a) ≤ 32*a.b.slots.length + 96 := by
  have beg := ackPrefixBound a
  have arg : (pendingSetupLog a.b).length ≤ 8 := Nat.le_of_ble_eq_true rfl
  have branch : (queryTestLog a.b).length = 2 := rfl
  have edge : cost (pendingCharge charge) [.step (callEvent a.b .pending)] = 1 := rfl
  have child : cost (pendingCharge charge) [.nested .pending (.inl (queryTrace a))] =
      (queryTrace a).length := rfl
  have bound := queryBound a
  unfold decisionTrace
  split <;> simp only [pendingRoute,costAppend,costSteps,edge,child] <;> omega

def streamSchedule (a : Invocation) := a.b.slots.map (pendingSlot a.b (fun v => mappedBytes (mapping a a.initial) v 8))

theorem decisionEqual (α : Type) {d : Invocation} (same : a.b = d.b)
    (metadata : streamSchedule a = streamSchedule d) :
    decisionTrace α a = decisionTrace α d := by
  have child : queryTrace a = queryTrace d := by
    unfold queryTrace pendingKey
    unfold streamSchedule at metadata
    rw [metadata,same]
  unfold decisionTrace pendingRoute
  rw [ackPrefixEqual same,child,same]

end Quic.FramesOut.RISCV64
