import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64PutTests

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


noncomputable def varintsLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) :=
  pendingLog (Sum PutLog α) p b ring ++
    (capLog p b).map Observation.step ++
    (idArgsLog b).map Observation.step ++
    fieldLog α p b calls .streamID ++
    (idDoneLog b).map Observation.step ++
    (offsetArgsLog b).map Observation.step ++
    fieldLog α p b calls .streamOffset ++
    (offsetDoneLog b).map Observation.step

theorem varintsCost {α : Type} (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (charge : α → Nat)
    (head : cost (gateCharge (varintCharge charge))
      (pendingLog (Sum PutLog α) p b ring) ≤ 100) :
    cost (gateCharge (varintCharge charge)) (varintsLog α p b calls ring) ≤ 240 := by
  unfold varintsLog
  simp only [costAppend,costSteps,fieldCost]
  have len : (capLog p b).length + (idArgsLog b).length + (idDoneLog b).length +
      (offsetArgsLog b).length + (offsetDoneLog b).length ≤ 14 :=
    Nat.le_of_ble_eq_true rfl
  omega

theorem throughVarints (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q) :
    let log := varintsLog rest.Log os.profile a.b a.calls ring
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest)) log a.initial t ∧
      Active a t 180 ∧
      Encoded os.profile a.b fit .streamID (bytes t.mem) ∧
      Encoded os.profile a.b fit .streamOffset (bytes t.mem) ∧
      cost (gateCharge (varintCharge charge)) log ≤ 240 := by
  obtain ⟨u,r0,active,bound⟩ := pendingPath e gate (varintChildren a rest)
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
    varintsCost os.profile a.b a.calls ring charge bound⟩

end Quic.StreamFrame.ARM64
