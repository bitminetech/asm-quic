import Proofs.QuicStreamFrameCompleted
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Empty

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

def invalidReturn {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (invalidLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem invalidCost {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (invalidReturn p b pre) ≤ cost charge pre + 20 := by
  rw [invalidReturn,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishInvalid (e : Loaded l a) {c : Children Arm64.State} {pre : List (Observation c.Log)}
    (head : Route engine os.profile a.b c pre a.initial s)
    (h : Active a s 488)
    (choice : answer a.b (bytes a.initial.mem) = .invalid) :
    ∃ t, Complete a c (invalidReturn os.profile a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := invalidExit e c h.exitAt
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same,mem]
    exact h.bank.rejected e.geometry (.inl rfl)

def smallReturn {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (smallLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem smallCost {α : Type} (p : Profile) (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (smallReturn p b pre) ≤ cost charge pre + 20 := by
  rw [smallReturn,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishSmall (e : Loaded l a) {c : Children Arm64.State} {pre : List (Observation c.Log)}
    (head : Route engine os.profile a.b c pre a.initial s)
    (h : Active a s 480)
    (choice : answer a.b (bytes a.initial.mem) = .tooSmall) :
    ∃ t, Complete a c (smallReturn os.profile a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := smallExit e c h.exitAt
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same,mem]
    exact h.bank.rejected e.geometry (.inr rfl)

end Quic.StreamFrame.ARM64
