import Proofs.QuicOnEERISCV64Mark

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire}

def checkedParametersLog (b : Buffers) (cur : Address) (α : Type) :=
  classifyLog b cur α ++ (duplicateLog b).map Observation.step

theorem checkDuplicate (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (checkedParametersLog a.b cur rest.Log) s t ∧
      MarkAt l a t (if q.params.isSome then 340 else 310) (cur+4) payload xs q mark := by
  obtain ⟨u,init,atValue⟩ := parametersExtension e z rest h read
  obtain ⟨t,test,done⟩ := duplicate e (decodedChildren a rest) atValue
  exact ⟨_,init.append test,done⟩

theorem repeatParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) (seen : q.params.isSome = true) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (checkedParametersLog a.b cur rest.Log ++
        (decodeRejectLog a.b).map Observation.step) s t ∧ Rejected a t malformed := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [if_pos seen] at after
  obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a rest)
    after.loop.scan.exit after.loop.scan.outside
  exact ⟨_,init.append err,reject⟩

theorem firstParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) (fresh : q.params = none) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (checkedParametersLog a.b cur rest.Log ++
        (markLog a.b).map Observation.step) s t ∧
      LoopAt l a t 96 (endOf (cur+4) payload) xs (remember q payload) (cur+4) := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [fresh,if_neg (by decide)] at after
  obtain ⟨t,step,done⟩ := saveParameters e (decodedChildren a rest) after fresh
  exact ⟨_,init.append step,done⟩

end Quic.OnEE.RISCV64
