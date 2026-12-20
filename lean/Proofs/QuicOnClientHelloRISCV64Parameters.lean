import Proofs.QuicOnClientHelloRISCV64Mark

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {wire payload xs : Wire}

def checkedParametersLog (b : Buffers) (cur : Address) (α : Type) :=
  arriveLog b cur 57 α ++ (duplicateLog b).map Observation.step

theorem checkDuplicate (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (read : OnEE.extension wire = some (57,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (checkedParametersLog a.b cur rest.Log) s t ∧
      MarkAt l a t (if q.params.isSome then 1412 else 1298) (cur+4) payload xs q mark := by
  obtain ⟨u,init,atValue⟩ := arriveExtension e z rest h read
  obtain ⟨t,test,done⟩ := duplicate e (decodedChildren a rest) atValue
  exact ⟨_,init.append test,done⟩

theorem repeatParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (read : OnEE.extension wire = some (57,payload,xs)) (seen : q.params.isSome = true) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (checkedParametersLog a.b cur rest.Log ++
        (decodeRejectLog a.b).map Observation.step) s t ∧ Rejected a t OnEE.malformed := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [if_pos seen] at after
  obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a rest)
    after.loop.scan.exit after.loop.scan.outside
  exact ⟨_,init.append err,reject⟩

theorem firstParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (read : OnEE.extension wire = some (57,payload,xs)) (fresh : q.params = none) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (checkedParametersLog a.b cur rest.Log ++
        (saveParamsLog a.b).map Observation.step) s t ∧
      LoopAt l a t 458 (endOf (cur+4) payload) xs (remember q payload) (cur+4) := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [fresh,if_neg (by decide)] at after
  obtain ⟨t,step,done⟩ := saveParameters e (decodedChildren a rest) after fresh
  exact ⟨_,init.append step,done⟩

theorem parametersCost {α : Type} (b : Buffers) (cur : Address) (count : α → Nat) :
    cost (wordCharge count) (checkedParametersLog b cur α) ≤ 162 := by
  rw [checkedParametersLog,costAppend,costSteps]
  have := arriveCost b cur 57 count
  have : (duplicateLog b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  omega

end Quic.OnClientHello.RISCV64
