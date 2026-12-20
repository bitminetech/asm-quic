import Proofs.QuicStreamFrameCompleted
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Empty

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

def invalidReturn {α : Type} (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (invalidLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem invalidCost {α : Type} (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (invalidReturn b pre) ≤ cost charge pre + 20 := by
  rw [invalidReturn,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishInvalid (e : Loaded l a) {c : Children RAMMachine} {pre : List (Observation c.Log)}
    (head : Route engine .linuxRV a.b c pre a.initial s)
    (h : Active l a s 390)
    (choice : answer a.b (bytes a a.initial) = .invalid) :
    ∃ t, Complete a c (invalidReturn a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := invalidExit e c h.exitAt
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same,mem]
    exact h.bank.rejected e.geometry (.inl rfl)

def smallReturn {α : Type} (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (smallLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem smallCost {α : Type} (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (smallReturn b pre) ≤ cost charge pre + 20 := by
  rw [smallReturn,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishSmall (e : Loaded l a) {c : Children RAMMachine} {pre : List (Observation c.Log)}
    (head : Route engine .linuxRV a.b c pre a.initial s)
    (h : Active l a s 386)
    (choice : answer a.b (bytes a a.initial) = .tooSmall) :
    ∃ t, Complete a c (smallReturn a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := smallExit e c h.exitAt
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same,mem]
    exact h.bank.rejected e.geometry (.inr rfl)

end Quic.StreamFrame.RISCV64
