import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Space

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


noncomputable def spaceLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (fit : representable b.q) :=
  varintsLog α b calls ring ++ (measureLog b).map Observation.step ++
    (roomLog b fit).map Observation.step

theorem throughSpace (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children RAMMachine) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q) :
    let log := spaceLog rest.Log a.b a.calls ring fit
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest)) log a.initial t ∧
      Space l a fit t ∧ Encoded .linuxRV a.b fit .streamID (bytes a t) ∧
      Encoded .linuxRV a.b fit .streamOffset (bytes a t) ∧
      cost (gateCharge (varintCharge charge)) log ≤ 248 := by
  obtain ⟨u,path,h,id,off,bound⟩ := throughVarints e gate z rest charge allowed fit data
  obtain ⟨v,steps,measured,header,unchanged⟩ := measure e h id off
  obtain ⟨t,guard,ready,same⟩ := checkRoom e measured header
  have initial : bytes a t = bytes a u := by
    exact same.trans unchanged
  refine ⟨t,(path.append (.block steps (measureScope e))).append
    (.block guard (roomScope e fit)),ready,initial.symm ▸ id,initial.symm ▸ off,?_⟩
  rw [spaceLog,costAppend,costAppend,costSteps,costSteps]
  have sizes : (measureLog a.b).length + (roomLog a.b fit).length ≤ 8 := by
    unfold roomLog;split <;> exact Nat.le_of_ble_eq_true rfl
  omega

theorem headerTooLarge (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children RAMMachine) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (short : a.b.q.room < overhead a.b.q fit) :
    let log := smallReturn a.b (spaceLog rest.Log a.b a.calls ring fit)
    ∃ t, Complete a (gateChildren a ring (varintChildren a z rest)) log t ∧
      cost (gateCharge (varintCharge charge)) log ≤ 268 := by
  obtain ⟨s,path,h,_,_,bound⟩ := throughSpace e gate z rest charge allowed fit data
  have active := h.active
  rw [if_pos short] at active
  obtain ⟨t,ok⟩ := finishSmall e path active (smallAnswer _ allowed fit data (by unfold minimum;omega))
  exact ⟨t,ok,Nat.le_trans (smallCost a.b _ _) (Nat.add_le_add_right bound 20)⟩

end Quic.StreamFrame.RISCV64
