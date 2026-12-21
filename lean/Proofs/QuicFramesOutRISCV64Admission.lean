import Proofs.QuicFramesOutGateCost
import Proofs.QuicFramesOutRISCV64GateTest


noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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


variable {n : Nat} {gate : MayElicit.Input}

variable {ring : Load .linuxRV} {m : Bytes}

def resultLog (b : Buffers) : GateUse → List Event
  | .crypto => cryptoGateTestLog b
  | .ping => pingGateTestLog b

def admittedAt : GateUse → Nat
  | .crypto => 512
  | .ping => 926

def refusedAt : GateUse → Nat
  | .crypto => 794
  | .ping => 970

def admissionLog (α : Type) (b : Buffers) (ring : Load .linuxRV) (c : GateUse) :
    List (Observation (Sum MayElicit.Contract.Observations α)) :=
  ((gateSetupLog b c).map Observation.step ++
    ([callEvent b (gateCall c)].map Observation.step ++
      [.nested .admission (.inl (MayElicit.Contract.planned .linuxRV (gateKey .linuxRV b ring c)))])) ++
    (resultLog b c).map Observation.step

theorem admissionCost {α : Type} (charge : α → Nat) (b : Buffers) (c : GateUse)
    (len : (MayElicit.Contract.planned .linuxRV (gateKey .linuxRV b ring c)).length =
      MayElicit.Resources.steps .linuxRV) :
    cost (gateCharge charge) (admissionLog α b ring c) ≤ 60 := by
  rw [admissionLog,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costGate,len]
  cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem checkAdmission (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine)
    (c : GateUse) {q : Quic.FramesOut.State} (h : Live l a s (gateStart c) q)
    (fixed : FixedGate a.b q.app.gate) :
    let log := admissionLog rest.Log a.b ring c
    let go := MayElicit.allowed {q.app.gate with needsReference := c.need}
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest) log s t ∧
      Live l a t (if go then admittedAt c else refusedAt c) q ∧
      ∀ charge, cost (gateCharge charge) log ≤ 60 := by
  obtain ⟨act,m,bank,data⟩ := h
  have values := data.gateValues e.geometry e.fields (fun _ fit => mappedWord fit rfl) fixed
  obtain ⟨u,run,afterGate,len⟩ := throughGate e z rest
    ⟨c,q.app.gate,m,q.app.wire.length⟩ act bank values data.keep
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
    rw [bytes_mem_congr mem]
    exact afterGate.bank
  · obtain ⟨t,path,mem,_,active⟩ := pingGateTest e afterGate.active afterGate.result
    refine ⟨t,.append run (.block path (pingGateTestScope e)),⟨active,m,?_,data⟩,
      fun charge => admissionCost charge a.b .ping len⟩
    rw [bytes_mem_congr mem]
    exact afterGate.bank

end Quic.FramesOut.RISCV64
