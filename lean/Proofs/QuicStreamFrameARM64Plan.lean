import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Clip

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


noncomputable def planLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (fit : representable b.q) :=
  let head := spaceLog α p b calls ring ++ (countLog b).map Observation.step
  if b.q.count ≤ spare b.q fit then head
  else if spare b.q fit = 0 then head ++ (testSpareLog b).map Observation.step
  else head ++ (testSpareLog b).map Observation.step ++ (clipLog b).map Observation.step

theorem planCost (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (fit : representable b.q)
    (charge : α → Nat)
    (prior : cost (gateCharge (varintCharge charge)) (spaceLog α p b calls ring) ≤ 248) :
    cost (gateCharge (varintCharge charge)) (planLog α p b calls ring fit) ≤ 256 := by
  have len : (countLog b).length + (testSpareLog b).length + (clipLog b).length ≤ 8 :=
    Nat.le_of_ble_eq_true rfl
  unfold planLog
  dsimp only
  split
  · rw [costAppend,costSteps];omega
  split <;> simp only [costAppend,costSteps] <;> omega

theorem noPayloadRoom (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (equal : a.b.q.room = overhead a.b.q fit) (positive : 0 < a.b.q.count) :
    let log := smallReturn os.profile a.b (planLog rest.Log os.profile a.b a.calls ring fit)
    ∃ t, Complete a (gateChildren a ring (varintChildren a rest)) log t ∧
      cost (gateCharge (varintCharge charge)) log ≤ 276 := by
  obtain ⟨u,head,h,_,_,bound⟩ := throughSpace e gate z rest charge allowed fit data
  obtain ⟨v,test,offer,rem,_⟩ := compareCount e h (Nat.le_of_eq equal.symm)
  have zero : spare a.b.q fit = 0 := by unfold spare;omega
  have short : ¬ a.b.q.count ≤ spare a.b.q fit := by omega
  rw [if_neg short] at offer
  obtain ⟨s,check,stop,_,_⟩ := testSpare e offer rem
  rw [if_pos zero] at stop
  have path : Route engine os.profile a.b (gateChildren a ring (varintChildren a rest)) (planLog rest.Log os.profile a.b a.calls ring fit) a.initial s := by
    simp only [planLog,if_neg short,if_pos zero]
    exact (head.append (.block test (countScope e))).append (.block check (testSpareScope e))
  have fail : a.b.q.room < minimum a.b.q fit := by unfold minimum;split <;> omega
  obtain ⟨t,ok⟩ := finishSmall e path stop.active (smallAnswer _ allowed fit data fail)
  have lim := planCost rest.Log os.profile a.b a.calls ring fit charge bound
  exact ⟨t,ok,Nat.le_trans (smallCost os.profile a.b _ _) (Nat.add_le_add_right lim 20)⟩

theorem throughPlan (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a)
    (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    let log := planLog rest.Log os.profile a.b a.calls ring fit
    let work := plan a.b.q fit
    reachesReader a.b.q fit ∧
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a rest)) log a.initial t ∧
      Offer a fit t 232 work.count work.fin ∧
      Encoded os.profile a.b fit .streamID (bytes t.mem) ∧
      Encoded os.profile a.b fit .streamOffset (bytes t.mem) ∧
      cost (gateCharge (varintCharge charge)) log ≤ 256 := by
  have ok : overhead a.b.q fit ≤ a.b.q.room := by unfold minimum at room;omega
  have strict : 0 < a.b.q.count → overhead a.b.q fit < a.b.q.room := by
    unfold minimum at room;split at room <;> omega
  have active : a.b.q.count ≠ 0 ∨ a.b.q.fin = true := by
    unfold empty at data
    cases f : a.b.q.fin <;> simp [f] at data ⊢
    exact data
  refine ⟨⟨allowed,active,ok,strict⟩,?_⟩
  obtain ⟨u,head,h,id,off,bound⟩ := throughSpace e gate z rest charge allowed fit data
  have lim := planCost rest.Log os.profile a.b a.calls ring fit charge bound
  obtain ⟨v,test,offer,rem,same⟩ := compareCount e h ok
  have run := head.append (.block test (countScope e))
  by_cases enough : a.b.q.count ≤ spare a.b.q fit
  · rw [if_pos enough] at offer
    refine ⟨v,?_,?_,same.symm ▸ id,same.symm ▸ off,lim⟩
    · simp only [planLog,if_pos enough];exact run
    · rw [(selectedAll enough).1,(selectedAll enough).2];exact offer
  rw [if_neg enough] at offer
  have short : spare a.b.q fit < a.b.q.count := by omega
  have pos : 0 < a.b.q.count := by omega
  have nonzero : spare a.b.q fit ≠ 0 := by have := strict pos;unfold spare;omega
  obtain ⟨s,check,partialOffer,left,unchanged⟩ := testSpare e offer rem
  rw [if_neg nonzero] at partialOffer
  obtain ⟨t,move,chosen,finalMem⟩ := clip e partialOffer left
  have eq := finalMem.trans (unchanged.trans same)
  refine ⟨t,?_,?_,eq.symm ▸ id,eq.symm ▸ off,lim⟩
  · simp only [planLog,if_neg enough,if_neg nonzero]
    exact (run.append (.block check (testSpareScope e))).append (.block move (clipScope e))
  · rw [(selectedSome short).1,(selectedSome short).2];exact chosen

end Quic.StreamFrame.ARM64
