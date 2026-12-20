import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Space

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


noncomputable def spaceLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) :=
  varintsLog α p b calls ring ++ (measureLog p b).map Observation.step ++
    (roomLog b).map Observation.step

theorem throughSpace (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q) :
    let log := spaceLog rest.Log os.profile a.b a.calls ring
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest)) log a.initial t ∧
      Space a fit t ∧ Encoded os.profile a.b fit .streamID (bytes t.mem) ∧
      Encoded os.profile a.b fit .streamOffset (bytes t.mem) ∧
      cost (gateCharge (varintCharge charge)) log ≤ 248 := by
  obtain ⟨u,path,h,id,off,bound⟩ := throughVarints e gate z rest charge allowed fit data
  obtain ⟨v,steps,measured,header,unchanged⟩ := measure e h id off
  obtain ⟨t,guard,ready,same⟩ := checkRoom e measured header
  have initial : bytes t.mem = bytes u.mem := by
    exact same.trans unchanged
  refine ⟨t,(path.append (.block steps (measureScope e))).append
    (.block guard (roomScope e)),ready,initial.symm ▸ id,initial.symm ▸ off,?_⟩
  rw [spaceLog,costAppend,costAppend,costSteps,costSteps]
  have sizes : (measureLog os.profile a.b).length + (roomLog a.b).length ≤ 8 := by
    exact Nat.le_of_ble_eq_true rfl
  omega

theorem headerTooLarge (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (short : a.b.q.room < overhead a.b.q fit) :
    let log := smallReturn os.profile a.b (spaceLog rest.Log os.profile a.b a.calls ring)
    ∃ t, Complete a (gateChildren a ring (varintChildren a rest)) log t ∧
      cost (gateCharge (varintCharge charge)) log ≤ 268 := by
  obtain ⟨s,path,h,_,_,bound⟩ := throughSpace e gate z rest charge allowed fit data
  have active := h.active
  rw [if_pos short] at active
  obtain ⟨t,ok⟩ := finishSmall e path active (smallAnswer _ allowed fit data (by unfold minimum;omega))
  exact ⟨t,ok,Nat.le_trans (smallCost os.profile a.b _ _) (Nat.add_le_add_right bound 20)⟩

end Quic.StreamFrame.ARM64
