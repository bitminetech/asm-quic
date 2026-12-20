import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64SizeCall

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

open Quic.Put24.Contract (Profile Public)

noncomputable def lengthLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (fit : representable b.q) :=
  planLog (Sum Public α) b calls ring fit ++ (stageSizeLog b).map Observation.step ++
    sizeCallLog α b calls

theorem lengthCost (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (fit : representable b.q) (charge : α → Nat)
    (bound : cost (gateCharge (varintCharge (lengthCharge .linuxRV charge)))
      (planLog (Sum Public α) b calls ring fit) ≤ 256) :
    cost (gateCharge (varintCharge (lengthCharge .linuxRV charge)))
      (lengthLog α b calls ring fit) ≤ 276 := by
  have small : Vput2.Contract.steps .linuxRV ≤ 8 := by decide
  have len : (stageSizeLog b).length ≤ 11 := Nat.le_of_ble_eq_true rfl
  rw [lengthLog,costAppend,costAppend,costSteps,sizeCallCost]
  omega

theorem throughLength (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a) (size : LengthImage a)
    (rest : Children RAMMachine) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    let log := lengthLog rest.Log a.b a.calls ring fit
    reachesReader a.b.q fit ∧
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z (lengthChildren a rest)))
        log a.initial t ∧
      SizedFrame l a fit t ∧ cost (gateCharge (varintCharge (lengthCharge .linuxRV charge))) log ≤ 276 := by
  obtain ⟨reach,u,head,h,id,off,bound⟩ := throughPlan e gate z (lengthChildren a rest)
    (lengthCharge .linuxRV charge) allowed fit data room
  obtain ⟨v,stage,ready⟩ := stageSize e h id off
  obtain ⟨t,tail,result⟩ := sizeCall e size z ring rest ready
  exact ⟨reach,t,(head.append (.block stage (stageSizeScope e))).append tail,result,
    lengthCost _ a.b a.calls ring fit charge bound⟩

end Quic.StreamFrame.RISCV64
