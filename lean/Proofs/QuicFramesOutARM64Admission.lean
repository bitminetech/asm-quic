import Proofs.QuicFramesOutGateCost
import Proofs.QuicFramesOutARM64GateTest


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


variable {n : Nat} {gate : MayElicit.Input}

variable {ring : Load os.profile} {m : Bytes}

def resultLog (p : Profile) (b : Buffers) : GateUse → List Event
  | .crypto => cryptoGateTestLog p b
  | .ping => pingGateTestLog p b

def admittedAt : GateUse → Nat
  | .crypto => 620
  | .ping => 1120

def refusedAt : GateUse → Nat
  | .crypto => 952
  | .ping => 1160

def admissionLog (α : Type) (p : Profile) (b : Buffers) (ring : Load p) (c : GateUse) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  ((gateSetupLog p b c).map Observation.step ++
    ([callEvent b (gateCall c)].map Observation.step ++
      [.nested .admission (.inl (MayElicit.Contract.planned p (gateKey p b ring c)))])) ++
    (resultLog p b c).map Observation.step

theorem admissionCost {α : Type} (charge : α → Nat) (b : Buffers) (c : GateUse)
    (len : (MayElicit.Contract.planned os.profile (gateKey os.profile b ring c)).length =
      MayElicit.Resources.steps os.profile) :
    cost (gateCharge charge) (admissionLog α os.profile b ring c) ≤ 60 := by
  rw [admissionLog,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costGate,len]
  cases os <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem checkAdmission (e : Loaded l a) (z : GateImage a ring) (rest : Children Arm64.State)
    (c : GateUse) {q : Quic.FramesOut.State} (h : Live a s (gateStart c) q)
    (fixed : FixedGate a.b q.app.gate) :
    let log := admissionLog rest.Log os.profile a.b ring c
    let go := MayElicit.allowed {q.app.gate with needsReference := c.need}
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest) log s t ∧
      Live a t (if go then admittedAt c else refusedAt c) q ∧
      ∀ charge, cost (gateCharge charge) log ≤ 60 := by
  obtain ⟨act,m,bank,data⟩ := h
  have values := data.gateValues e.geometry e.fields (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) fixed
  obtain ⟨u,run,afterGate,len⟩ := throughGate e z rest
    ⟨c,q.app.gate,m,q.app.wire.length⟩ act bank values
  have next : (if decision q.app.gate c = 0 then refusedAt c else admittedAt c) =
      (if MayElicit.allowed {q.app.gate with needsReference := c.need} then admittedAt c else refusedAt c) := by
    rw [decision_eq]
    cases MayElicit.allowed {q.app.gate with needsReference := c.need} <;> rfl
  dsimp only
  rw [← next]
  cases c
  · obtain ⟨t,path,mem,_,active⟩ := cryptoGateTest e afterGate.active afterGate.result
    refine ⟨t,.append run (.block path (cryptoGateTestScope e)),⟨active,m,?_,data⟩,
      fun charge => admissionCost charge a.b .crypto len⟩
    rw [mem]
    exact afterGate.bank
  · obtain ⟨t,path,mem,_,active⟩ := pingGateTest e afterGate.active afterGate.result
    refine ⟨t,.append run (.block path (pingGateTestScope e)),⟨active,m,?_,data⟩,
      fun charge => admissionCost charge a.b .ping len⟩
    rw [mem]
    exact afterGate.bank

end Quic.FramesOut.ARM64
