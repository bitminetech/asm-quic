import Proofs.QuicStreamFrameCompleted
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Report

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

open MayElicit.Contract (Observations)

abbrev Complete (a : Invocation) (c : Children RAMMachine) :=
  Completed engine .linuxRV a.b c (bytes a) (restores a)
    (fun s v => HasWord s 10 v) a.initial

def admissionLog (α : Type) (b : Buffers) (ring : Load .linuxRV) :
    List (Observation (Sum Observations α)) :=
  ((⟨b.entry,fetchWidth b.entry 0,[]⟩ :: (gatePrefix b ++ [callEvent b .gate])).map Observation.step ++
    [.nested .admission (.inl (gateTrace b ring))]) ++ (checkLog b).map Observation.step

theorem admissionPath (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest)
        (admissionLog rest.Log a.b ring) a.initial t ∧
      Active l a t (if admitted a.b.q then 76 else 374) ∧
      (gateTrace a.b ring).length = MayElicit.Resources.steps .linuxRV := by
  obtain ⟨u,head,⟨v,live,done⟩,len⟩ := throughGate e z rest
  obtain ⟨t,branch,h⟩ := checkGate e (gateExit e live done)
  exact ⟨t,head.append (.block branch (checkScope e)),h,len⟩

theorem admissionCost (b : Buffers) {α : Type} (charge : α → Nat)
    (len : (gateTrace b ring).length = MayElicit.Resources.steps .linuxRV) :
    cost (gateCharge charge) (admissionLog α b ring) ≤ 92 := by
  rw [admissionLog,costAppend,costAppend,costSteps,costSteps,costGate,len]
  exact Nat.le_of_ble_eq_true rfl

def deferredLog {α : Type} (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (blockedLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem deferredCost {α : Type} (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (deferredLog b pre) ≤ cost charge pre + 20 := by
  rw [deferredLog,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishDeferred (e : Loaded l a) {c : Children RAMMachine} {pre : List (Observation c.Log)}
    (head : Route engine .linuxRV a.b c pre a.initial s)
    (h : Active l a s 374)
    (choice : answer a.b (bytes a a.initial) = .deferred) :
    ∃ t, Complete a c (deferredLog a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := deferExit e c h.exitAt h.report
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [choice];exact result
  · rw [choice,same]
    exact h.bank.deferred e.geometry mem

theorem admissionDeferred (e : Loaded l a) (z : GateImage a ring)
    (rest : Children RAMMachine) (charge : rest.Log → Nat) (blocked : admitted a.b.q = false) :
    let log := deferredLog a.b (admissionLog rest.Log a.b ring)
    ∃ t, Complete a (gateChildren a ring rest) log t ∧ cost (gateCharge charge) log ≤ 112 := by
  obtain ⟨s,path,h,len⟩ := admissionPath e z rest
  simp only [blocked,Bool.false_eq_true,if_false] at h
  obtain ⟨t,ok⟩ := finishDeferred e path h (blockedAnswer _ blocked)
  exact ⟨t,ok,Nat.le_trans (deferredCost a.b _ _) (Nat.add_le_add_right (admissionCost a.b charge len) 20)⟩

end Quic.StreamFrame.RISCV64
