import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64SizeCall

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

open Quic.Put24.Contract (Public)

noncomputable def lengthLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (fit : representable b.q) :=
  planLog (Sum Public α) p b calls ring fit ++ (stageSizeLog p b).map Observation.step ++
    sizeCallLog α p b calls

theorem lengthCost (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (fit : representable b.q) (charge : α → Nat)
    (bound : cost (gateCharge (varintCharge (lengthCharge p charge)))
      (planLog (Sum Public α) p b calls ring fit) ≤ 256) :
    cost (gateCharge (varintCharge (lengthCharge p charge)))
      (lengthLog α p b calls ring fit) ≤ 276 := by
  have small : Vput2.Contract.steps p ≤ 8 := by cases p <;> decide
  have len : (stageSizeLog p b).length ≤ 11 := Nat.le_of_ble_eq_true rfl
  rw [lengthLog,costAppend,costAppend,costSteps,sizeCallCost]
  omega

theorem throughLength (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a) (size : LengthImage a)
    (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    let log := lengthLog rest.Log os.profile a.b a.calls ring fit
    reachesReader a.b.q fit ∧
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a (lengthChildren a rest)))
        log a.initial t ∧
      SizedFrame a fit t ∧ cost (gateCharge (varintCharge (lengthCharge os.profile charge))) log ≤ 276 := by
  obtain ⟨reach,u,head,h,id,off,bound⟩ := throughPlan e gate z (lengthChildren a rest)
    (lengthCharge os.profile charge) allowed fit data room
  obtain ⟨v,stage,ready⟩ := stageSize e h id off
  obtain ⟨t,tail,result⟩ := sizeCall e size ring rest ready
  exact ⟨reach,t,(head.append (.block stage (stageSizeScope e))).append tail,result,
    lengthCost _ os.profile a.b a.calls ring fit charge bound⟩

end Quic.StreamFrame.ARM64
