import Proofs.QuicAppFramesARM64ThroughPublish
import Proofs.QuicAppFramesARM64Emit
import Proofs.QuicAppFramesARM64Clear
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 420000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


noncomputable def commitLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (count : UInt64) :
    Control → List (Observation (ControlLog α))
  | .done => (clearLog b .done).map Observation.step ++
      publishLog α p b calls .done count
  | .response => (clearLog b .response).map Observation.step ++
      markPath α p b calls .response
  | .retire => (retireClearLog b).map Observation.step ++
      publishLog α p b calls .retire count
  | .data => (clearLog b .data).map Observation.step ++
      publishLog α p b calls .data count
  | .streams => (clearLog b .streams).map Observation.step ++
      publishLog α p b calls .streams count

theorem commitCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (count : UInt64) (c : Control) :
    cost (controlCharge charge) (commitLog α p b calls count c) ≤ 40 := by
  cases c
  · have len : (clearLog b .done).length ≤ 7 := Nat.le_of_ble_eq_true rfl
    have := publishCost charge p b calls .done count
    rw [commitLog,costAppend,costSteps]
    omega
  · have len : (clearLog b .response).length ≤ 7 := Nat.le_of_ble_eq_true rfl
    have := markCost charge p b calls .response
    rw [commitLog,costAppend,costSteps]
    exact Nat.le_trans (Nat.add_le_add len this) (by decide)
  · have len : (retireClearLog b).length ≤ 7 := Nat.le_of_ble_eq_true rfl
    have := publishCost charge p b calls .retire count
    rw [commitLog,costAppend,costSteps]
    omega
  · have len : (clearLog b .data).length ≤ 7 := Nat.le_of_ble_eq_true rfl
    have := publishCost charge p b calls .data count
    rw [commitLog,costAppend,costSteps]
    omega
  · have len : (clearLog b .streams).length ≤ 7 := Nat.le_of_ble_eq_true rfl
    have := publishCost charge p b calls .streams count
    rw [commitLog,costAppend,costSteps]
    omega

theorem published_eq (b : Buffers) (orig : Bytes) (c : Control) (q : Quic.AppFrames.State) :
    emitControl (readRequest b orig) q c = publishedState b
      {(encodedState b orig q c) with flags := q.flags &&& (~~~c.mask), pending := if c = Control.retire then false else q.pending} c := by
  let q' : Quic.AppFrames.State := {(encodedState b orig q c) with flags := q.flags &&& (~~~c.mask), pending := if c = Control.retire then false else q.pending}
  have pkt : c.packet b.q q' = c.packet (readRequest b orig) q := by
    funext i
    simp only [Control.packet,Control.record,q',encodedState,readRequest,request]
  change _ = publishedState b q' c
  rw [publishedState,pkt]
  simp only [emitControl,Control.gate,q',encodedState]

theorem commitControl (e : Loaded l a) (recImage : RecordImage a)
    (mark : MarkImage a) (ring : Load os.profile) (rest : Children Arm64.State)
    (c : Control) {m : Bytes}
    (act : Active a s (encodedPC c) (q.wire.length + (c.encode (readRequest a.b (bytes a.initial.mem))).length))
    (bank : Prepared a m s c)
    (view : ControlView a.b (bytes a.initial.mem) m (encodedState a.b (bytes a.initial.mem) q c))
    (allowed : MayElicit.allowed {q.gate with needsReference := c.need} = true) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest)
        (commitLog rest.Log os.profile a.b a.calls q.gate.referenceCount c) s t ∧
      Scheduled a t (controlEnd c) (emitControl (readRequest a.b (bytes a.initial.mem)) q c) := by
  have g := e.geometry
  rw [← List.length_append] at act
  cases c
  · obtain ⟨v,path,ready,kept⟩ := clearControl e .done act bank.1 view.flags
    obtain ⟨t,ran,done⟩ := throughPublish e recImage mark ring rest .done ready
      ⟨kept,by intro eq;cases eq⟩ (view.clear g .done) allowed
    refine ⟨t,.append (.block path (clearScope e .done)) ran,?_⟩
    rw [published_eq]
    simp only [reduceCtorEq,if_false,if_true,↓reduceIte]
    exact done
  · obtain ⟨v,path,ready,kept⟩ := clearControl e .response act bank.1 view.flags
    obtain ⟨t,ran,done⟩ := throughResponse e mark ring rest
      (q := {(encodedState a.b (bytes a.initial.mem) q .response) with flags := q.flags &&& (~~~Control.response.mask)})
      ⟨ready,_,kept,view.clear g .response⟩
    refine ⟨t,.append (.block path (clearScope e .response)) ran,?_⟩
    rw [published_eq]
    simp only [reduceCtorEq,if_false,if_true,↓reduceIte]
    exact done
  · obtain ⟨v,path,ready,kept,scope⟩ := clearRetire e act bank
    obtain ⟨t,ran,done⟩ := throughPublish e recImage mark ring rest .retire ready kept
      (view.retire g) allowed
    have eq : q.flags &&& (~~~Control.retire.mask) = q.flags := by
      apply UInt64.eq_of_toBitVec_eq
      exact BitVec.and_allOnes
    refine ⟨t,.append (.block path scope) ran,?_⟩
    rw [published_eq,eq]
    simp only [reduceCtorEq,if_false,if_true,↓reduceIte]
    exact done
  · obtain ⟨v,path,ready,kept⟩ := clearControl e .data act bank.1 view.flags
    obtain ⟨t,ran,done⟩ := throughPublish e recImage mark ring rest .data ready
      ⟨kept,by intro eq;cases eq⟩ (view.clear g .data) allowed
    refine ⟨t,.append (.block path (clearScope e .data)) ran,?_⟩
    rw [published_eq]
    simp only [reduceCtorEq,if_false,if_true,↓reduceIte]
    exact done
  · obtain ⟨v,path,ready,kept⟩ := clearControl e .streams act bank.1 view.flags
    obtain ⟨t,ran,done⟩ := throughPublish e recImage mark ring rest .streams ready
      ⟨kept,by intro eq;cases eq⟩ (view.clear g .streams) allowed
    refine ⟨t,.append (.block path (clearScope e .streams)) ran,?_⟩
    rw [published_eq]
    simp only [reduceCtorEq,if_false,if_true,↓reduceIte]
    exact done

end Quic.AppFrames.ARM64
