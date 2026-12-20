import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64PutTests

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

open Quic.Put24.Contract (Profile)

noncomputable def varintsLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) :=
  pendingLog (Sum PutLog α) b ring ++
    (capLog b).map Observation.step ++
    (idArgsLog b).map Observation.step ++
    fieldLog α b calls .streamID ++
    (idDoneLog b).map Observation.step ++
    (offsetArgsLog b).map Observation.step ++
    fieldLog α b calls .streamOffset ++
    (offsetDoneLog b).map Observation.step

theorem varintsCost {α : Type} (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (charge : α → Nat)
    (head : cost (gateCharge (varintCharge charge))
      (pendingLog (Sum PutLog α) b ring) ≤ 100) :
    cost (gateCharge (varintCharge charge)) (varintsLog α b calls ring) ≤ 240 := by
  unfold varintsLog
  simp only [costAppend,costSteps,fieldCost]
  have len : (capLog b).length + (idArgsLog b).length + (idDoneLog b).length +
      (offsetArgsLog b).length + (offsetDoneLog b).length ≤ 14 :=
    Nat.le_of_ble_eq_true rfl
  omega

theorem throughVarints (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children RAMMachine) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q) :
    let log := varintsLog rest.Log a.b a.calls ring
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest)) log a.initial t ∧
      Active l a t 138 ∧
      Encoded .linuxRV a.b fit .streamID (bytes a t) ∧
      Encoded .linuxRV a.b fit .streamOffset (bytes a t) ∧
      cost (gateCharge (varintCharge charge)) log ≤ 240 := by
  obtain ⟨u,r0,active,bound⟩ := pendingPath e gate (varintChildren a z rest)
    (varintCharge charge) allowed fit
  rw [if_neg data] at active
  obtain ⟨v,r1,h1,stage⟩ := setCap e fit active
  obtain ⟨w,r2,h2⟩ := idArgs e h1 stage
  obtain ⟨x,r3,h3⟩ := throughPut e z ring rest h2
  obtain ⟨y,r4,h4,prior⟩ := idDone e h3
  obtain ⟨s,r5,h5⟩ := offsetArgs e h4 prior
  obtain ⟨q,r6,h6⟩ := throughPut e z ring rest h5
  obtain ⟨t,r7,h7,id,off⟩ := offsetDone e h6
  have run := r0.append (.block r1 (capScope e))
  have first := (run.append (.block r2 (idArgsScope e))).append r3
  have second := ((first.append (.block r4 (idDoneScope e))).append
    (.block r5 (offsetArgsScope e))).append r6
  exact ⟨t,second.append (.block r7 (offsetDoneScope e)),h7,id,off,
    varintsCost a.b a.calls ring charge bound⟩

end Quic.StreamFrame.RISCV64
