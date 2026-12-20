import Proofs.QuicAppFramesARM64Feed
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64PutArgs

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

variable {j : Field} {m : Bytes} {n : Nat}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Quic.StreamFrame.Registered (Placed)

def fieldEnd (j : Field) := nextPC j

def oneFieldLog (p : Profile) (b : Buffers) (n : Nat) (j : Field) :=
  feedLog p b j ++ copyLog p b n j 0 (j.encoded b.q).length

theorem oneFieldCost (p : Profile) (b : Buffers) (n : Nat) (j : Field) :
    (oneFieldLog p b n j).length ≤ 50 := by
  have feed : (feedLog p b j).length = 2 := rfl
  have := j.small b.q
  rw [oneFieldLog,List.length_append,feed,copyCost]
  omega

theorem writeField (e : Loaded l a) (res : PutResult a m n j s)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t m', Path engine os.profile a.b (oneFieldLog os.profile a.b n j) s t ∧
      Active a t (fieldEnd j) (n + (j.encoded a.b.q).length) ∧
      Placed m m' (a.b.atByte n) (j.encoded a.b.q) ∧
      Prepared a m' t j.control ∧
      Scoped os.profile a.b (oneFieldLog os.profile a.b n j) := by
  obtain ⟨u,setup,ready⟩ := beginField e res fit
  obtain ⟨v,path,final,put,retire⟩ := copyField e ready
  have scope := (feedScope e j).append (copyScope e fit (Nat.zero_add _))
  obtain ⟨m',placed,bank⟩ := res.slots.placed e.geometry fit put
  exact ⟨v,m',setup.append path,final,placed,⟨bank,fun eq => retire (by cases j <;> first | rfl | cases eq)⟩,scope⟩

noncomputable def encodeLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (n : Nat) (j : Field) : List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  (argsLog p b j).map Observation.step ++ fieldLog α p b calls j ++
    (oneFieldLog p b n j).map Observation.step

theorem encodeCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p)
    (n : Nat) (j : Field) :
    cost (gateCharge (varintCharge charge)) (encodeLog α p b calls n j) ≤ 118 := by
  have setup : (argsLog p b j).length = 5 := by cases j <;> rfl
  have := oneFieldCost p b n j
  rw [encodeLog,costAppend,costAppend,costSteps,costSteps,fieldCost,setup]
  omega

theorem encodeField (e : Loaded l a) (z : PutImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (j : Field) (h : Active a s (fieldBegin j) n)
    (bank : Prepared a m s j.control)
    (data : ControlData a.b m)
    (needed : j = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t m', Route engine os.profile a.b (gateChildren a ring (varintChildren a rest))
        (encodeLog rest.Log os.profile a.b a.calls n j) s t ∧
      Active a t (fieldEnd j) (n + (j.encoded a.b.q).length) ∧
      Placed m m' (a.b.atByte n) (j.encoded a.b.q) ∧
      Prepared a m' t j.control := by
  obtain ⟨u,setup,ready,ok⟩ := prepareField e j h bank data needed
  obtain ⟨v,ran,result⟩ := throughPut e z ring rest ready
  obtain ⟨t,m',steps,act,put,slots,scope⟩ := writeField e result fit
  exact ⟨t,m',Route.append (Route.append (.block setup ok) ran) (.block steps scope),act,put,slots⟩

end Quic.AppFrames.ARM64
