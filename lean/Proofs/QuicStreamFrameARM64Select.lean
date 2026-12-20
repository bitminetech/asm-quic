import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Reject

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

def allowedLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) :=
  admissionLog α p b ring ++ (offsetLog b).map Observation.step

theorem allowedPath (e : Loaded l a) (z : GateImage a ring)
    (rest : Children Arm64.State) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true) :
    let log := allowedLog rest.Log os.profile a.b ring
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest) log a.initial t ∧
      Active a t (if representable a.b.q then 120 else 488) ∧
      cost (gateCharge charge) log ≤ 96 := by
  obtain ⟨s,path,h,len⟩ := admissionPath e z rest
  rw [if_pos allowed] at h
  obtain ⟨t,steps,flags⟩ := offsetGuard e h
  refine ⟨t,path.append (.block steps (offsetScope e)),flags,?_⟩
  rw [allowedLog,costAppend,costSteps]
  have bound := admissionCost a.b charge len
  exact Nat.add_le_add bound (show (offsetLog a.b).length ≤ 4 from Nat.le_of_ble_eq_true rfl)

theorem offsetRejected (e : Loaded l a) (z : GateImage a ring)
    (rest : Children Arm64.State) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true)
    (bad : ¬representable a.b.q) :
    let log := invalidReturn os.profile a.b (allowedLog rest.Log os.profile a.b ring)
    ∃ t, Complete a (gateChildren a ring rest) log t ∧ cost (gateCharge charge) log ≤ 116 := by
  obtain ⟨s,path,h,bound⟩ := allowedPath e z rest charge allowed
  rw [if_neg bad] at h
  obtain ⟨t,ok⟩ := finishInvalid e path h (badOffsetAnswer _ allowed bad)
  exact ⟨t,ok,Nat.le_trans (invalidCost os.profile a.b _ _) (Nat.add_le_add_right bound 20)⟩

def pendingLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) :=
  allowedLog α p b ring ++ (emptyLog b).map Observation.step

theorem pendingPath (e : Loaded l a) (z : GateImage a ring)
    (rest : Children Arm64.State) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true) (fit : representable a.b.q) :
    let log := pendingLog rest.Log os.profile a.b ring
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest) log a.initial t ∧
      Active a t (if empty a.b.q then 468 else 132) ∧
      cost (gateCharge charge) log ≤ 100 := by
  obtain ⟨s,path,h,bound⟩ := allowedPath e z rest charge allowed
  rw [if_pos fit] at h
  obtain ⟨t,steps,flags⟩ := emptyGuard e h
  refine ⟨t,path.append (.block steps (emptyScope e)),flags,?_⟩
  rw [pendingLog,costAppend,costSteps]
  exact Nat.add_le_add bound (show (emptyLog a.b).length ≤ 4 from Nat.le_of_ble_eq_true rfl)

theorem emptyDeferred (e : Loaded l a) (z : GateImage a ring)
    (rest : Children Arm64.State) (charge : rest.Log → Nat) (allowed : admitted a.b.q = true)
    (fit : representable a.b.q) (skip : empty a.b.q) :
    let log := deferredLog os.profile a.b (pendingLog rest.Log os.profile a.b ring)
    ∃ t, Complete a (gateChildren a ring rest) log t ∧ cost (gateCharge charge) log ≤ 120 := by
  obtain ⟨s,path,h,bound⟩ := pendingPath e z rest charge allowed fit
  rw [if_pos skip] at h
  obtain ⟨t,ok⟩ := finishDeferred e path h (emptyAnswer _ allowed fit skip)
  exact ⟨t,ok,Nat.le_trans (deferredCost os.profile a.b _ _) (Nat.add_le_add_right bound 20)⟩

end Quic.StreamFrame.ARM64
