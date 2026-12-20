import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Reject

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

def allowedLog (α : Type) (b : Buffers) (ring : Load .linuxRV) :=
  admissionLog α b ring ++ (offsetLog b).map Observation.step

theorem allowedPath (e : Loaded l a) (z : GateImage a ring)
    (rest : Children RAMMachine) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true) :
    let log := allowedLog rest.Log a.b ring
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest) log a.initial t ∧
      Active l a t (if representable a.b.q then 88 else 390) ∧
      cost (gateCharge charge) log ≤ 96 := by
  obtain ⟨s,path,h,len⟩ := admissionPath e z rest
  rw [if_pos allowed] at h
  obtain ⟨t,steps,flags⟩ := offsetGuard e h
  refine ⟨t,path.append (.block steps (offsetScope e)),flags,?_⟩
  rw [allowedLog,costAppend,costSteps]
  have bound := admissionCost a.b charge len
  exact Nat.add_le_add bound (show (offsetLog a.b).length ≤ 4 from Nat.le_of_ble_eq_true rfl)

theorem offsetRejected (e : Loaded l a) (z : GateImage a ring)
    (rest : Children RAMMachine) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true)
    (bad : ¬representable a.b.q) :
    let log := invalidReturn a.b (allowedLog rest.Log a.b ring)
    ∃ t, Complete a (gateChildren a ring rest) log t ∧ cost (gateCharge charge) log ≤ 116 := by
  obtain ⟨s,path,h,bound⟩ := allowedPath e z rest charge allowed
  rw [if_neg bad] at h
  obtain ⟨t,ok⟩ := finishInvalid e path h (badOffsetAnswer _ allowed bad)
  exact ⟨t,ok,Nat.le_trans (invalidCost a.b _ _) (Nat.add_le_add_right bound 20)⟩

def pendingLog (α : Type) (b : Buffers) (ring : Load .linuxRV) :=
  allowedLog α b ring ++ (emptyLog b).map Observation.step

theorem pendingPath (e : Loaded l a) (z : GateImage a ring)
    (rest : Children RAMMachine) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true) (fit : representable a.b.q) :
    let log := pendingLog rest.Log a.b ring
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest) log a.initial t ∧
      Active l a t (if empty a.b.q then 374 else 104) ∧
      cost (gateCharge charge) log ≤ 100 := by
  obtain ⟨s,path,h,bound⟩ := allowedPath e z rest charge allowed
  rw [if_pos fit] at h
  obtain ⟨t,steps,flags⟩ := emptyGuard e h
  refine ⟨t,path.append (.block steps (emptyScope e)),flags,?_⟩
  rw [pendingLog,costAppend,costSteps]
  exact Nat.add_le_add bound (show (emptyLog a.b).length ≤ 4 from Nat.le_of_ble_eq_true rfl)

theorem emptyDeferred (e : Loaded l a) (z : GateImage a ring)
    (rest : Children RAMMachine) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true)
    (fit : representable a.b.q) (skip : empty a.b.q) :
    let log := deferredLog a.b (pendingLog rest.Log a.b ring)
    ∃ t, Complete a (gateChildren a ring rest) log t ∧ cost (gateCharge charge) log ≤ 120 := by
  obtain ⟨s,path,h,bound⟩ := pendingPath e z rest charge allowed fit
  rw [if_pos skip] at h
  obtain ⟨t,ok⟩ := finishDeferred e path h (emptyAnswer _ allowed fit skip)
  exact ⟨t,ok,Nat.le_trans (deferredCost a.b _ _) (Nat.add_le_add_right bound 20)⟩

end Quic.StreamFrame.RISCV64
