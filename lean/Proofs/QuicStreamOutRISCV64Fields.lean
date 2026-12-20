import Proofs.QuicStreamOutRISCV64Feed
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64PutArgs

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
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

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFrame.Registered (Placed)

def fieldEnd (j : Field) := nextPC j

def oneFieldLog (b : Buffers) (n : Nat) (j : Field) :=
  feedLog b j ++ copyLog b n j 0 (j.encoded b.q).length

theorem oneFieldCost (b : Buffers) (n : Nat) (j : Field) :
    (oneFieldLog b n j).length ≤ 50 := by
  have feed : (feedLog b j).length = 2 := rfl
  have := j.small b.q
  rw [oneFieldLog,List.length_append,feed,copyCost]
  omega

theorem writeField (e : Loaded l a) (res : PutResult l a m n j s)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t m', Path engine .linuxRV a.b (oneFieldLog a.b n j) s t ∧
      Active l a t (fieldEnd j) (n + (j.encoded a.b.q).length) ∧
      Placed m m' (a.b.atByte n) (j.encoded a.b.q) ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) ∧
      Scoped .linuxRV a.b (oneFieldLog a.b n j) := by
  obtain ⟨u,setup,ready⟩ := beginField e res fit
  obtain ⟨v,path,final,put⟩ := copyField e ready
  have scope := (feedScope e j).append (copyScope e fit (Nat.zero_add _))
  obtain ⟨m',placed,bank⟩ := res.slots.placed e.geometry fit put
  exact ⟨v,m',setup.append path,final,placed,bank,scope⟩

noncomputable def encodeLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (n : Nat) (j : Field) : List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog α))) :=
  (argsLog b j).map Observation.step ++ fieldLog α b calls j ++
    (oneFieldLog b n j).map Observation.step

theorem encodeCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV)
    (n : Nat) (j : Field) :
    cost (gateCharge (varintCharge charge)) (encodeLog α b calls n j) ≤ 118 := by
  have setup : (argsLog b j).length = 5 := by cases j <;> rfl
  have := oneFieldCost b n j
  rw [encodeLog,costAppend,costAppend,costSteps,costSteps,fieldCost,setup]
  omega

theorem encodeField (e : Loaded l a) (z : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (j : Field) (h : Active l a s (fieldBegin j) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (data : ControlData a.b m)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t m', Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
        (encodeLog rest.Log a.b a.calls n j) s t ∧
      Active l a t (fieldEnd j) (n + (j.encoded a.b.q).length) ∧
      Placed m m' (a.b.atByte n) (j.encoded a.b.q) ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) := by
  obtain ⟨u,setup,ready,ok⟩ := prepareField e j h bank data
  obtain ⟨v,ran,result⟩ := throughPut e z ring rest ready
  obtain ⟨t,m',steps,act,put,slots,scope⟩ := writeField e result fit
  exact ⟨t,m',Route.append (Route.append (.block setup ok) ran) (.block steps scope),act,put,slots⟩

end Quic.StreamOut.RISCV64
