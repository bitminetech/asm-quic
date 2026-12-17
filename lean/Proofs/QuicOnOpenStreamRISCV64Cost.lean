import Proofs.QuicOnOpenStreamRISCV64Epilogue

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.Slot.Registered (Obs)

theorem initial_bound {es : List Obs} (lookup : LookupLog a es)
    (create : a.x.Active → (createTrace a.b a.x).length ≤ StreamNew.Registered.fuel a.x.layout) :
    cost (initialLog a.b a.x es) ≤ 68 + StreamNew.Registered.fuel a.x.layout := by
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
    (bound : (idsTrace a.b a.x i).length ≤ AssignIDs.workBound a.x.streams) :
    cost (successLog a.b a.x i) ≤ 46 + AssignIDs.workBound a.x.streams := by
  simp only [successLog,cost_append,cost_steps,cost_one,Observation.cost]
  simp only [idsLog,assignLog,skipLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem notification_bound (bound : (actionTrace a.b a.x).length ≤ 31) :
    cost (notificationLog a.b a.x) + (publishLog a.b a.x).length ≤ 46 := by
  simp only [notificationLog,cost_append,cost_steps,cost_one,Observation.cost]
  simp only [noticeLog,actionLog,appendTest,publishLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem complete_bound {es : List Obs} (lookup : LookupLog a es)
    (create : a.x.Active → (createTrace a.b a.x).length ≤ StreamNew.Registered.fuel a.x.layout)
    (last : cost (ending a.b a.x) ≤ 46 + AssignIDs.workBound a.x.streams) :
    cost ((initialLog a.b a.x es ++ ending a.b a.x) ++
      (exitLog a.b).map Observation.step) ≤ fuel a.x := by
  have bound := initial_bound lookup create
  have done : (exitLog a.b).length ≤ 12 := by simp [exitLog]
  rw [cost_append,cost_append,cost_steps,fuel]
  omega

end Quic.OnOpenStream.RISCV64
