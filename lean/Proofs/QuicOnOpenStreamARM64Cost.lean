import Proofs.QuicOnOpenStreamARM64Epilogue

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.Slot.Registered (Obs)

theorem initial_bound {es : List Obs} (lookup : LookupLog a es)
    (create : a.x.Active → (createTrace a.b a.x os).length ≤ StreamNew.Registered.fuel a.x.layout) :
    cost (initialLog a.b a.x es os) ≤ 68 + StreamNew.Registered.fuel a.x.layout := by
  have length := lookup_length lookup
  have gate : (gateLog a.b a.x).length ≤ 6 := by
    unfold gateLog
    split <;> simp [offsetLog,flagLog]
  have entry : (entryLog a.b).length ≤ 18 := by
    simp [entryLog,pushLog,connectLog,connLog]
  unfold initialLog lookupLog
  by_cases active : a.x.Active
  · have bound := create active
    rw [if_pos active]
    simp only [creationLog,cost_append,cost_steps,cost_one,Observation.cost]
    simp only [stageLog,createLog,newTest,List.length_append,List.length_cons,List.length_nil]
    omega
  · rw [if_neg active]
    simp only [cost_append,cost_steps,cost_one,cost_nil,Observation.cost]
    omega

theorem success_bound {i : Nat}
    (bound : (idsTrace a.b a.x i os).length ≤ AssignIDs.workBound a.x.streams) :
    cost (successLog a.b a.x i os) ≤ 46 + AssignIDs.workBound a.x.streams := by
  simp only [successLog,cost_append,cost_steps,cost_one,Observation.cost]
  simp only [idsLog,assignLog,skipLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem notification_bound (bound : (actionTrace a.b a.x os).length ≤ 31) :
    cost (notificationLog a.b a.x os) + (publishLog a.b a.x).length ≤ 46 := by
  simp only [notificationLog,cost_append,cost_steps,cost_one,Observation.cost]
  simp only [noticeLog,actionLog,appendTest,publishLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem complete_bound {es : List Obs} (lookup : LookupLog a es)
    (create : a.x.Active → (createTrace a.b a.x os).length ≤ StreamNew.Registered.fuel a.x.layout)
    (last : cost (ending a.b a.x os) ≤ 46 + AssignIDs.workBound a.x.streams) :
    cost ((initialLog a.b a.x es os ++ ending a.b a.x os) ++
      (exitLog a.b).map Observation.step) ≤ fuel a.x := by
  have bound := initial_bound lookup create
  have done : (exitLog a.b).length ≤ 12 := by simp [exitLog]
  rw [cost_append,cost_append,cost_steps,fuel]
  omega

end Quic.OnOpenStream.ARM64
