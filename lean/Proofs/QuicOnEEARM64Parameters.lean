import Proofs.QuicOnEEARM64Mark

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire}

def checkedParametersLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  classifyLog p b cur α ++ (duplicateLog b).map Observation.step

theorem checkDuplicate (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (checkedParametersLog os.profile a.b cur rest.Log) s t ∧
      MarkAt a t (if q.params.isSome then 484 else 444) (cur+4) payload xs q mark := by
  obtain ⟨u,init,atValue⟩ := parametersExtension e z rest h read
  obtain ⟨t,test,done⟩ := duplicate e (decodedChildren a rest) atValue
  exact ⟨_,init.append test,done⟩

theorem repeatParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) (seen : q.params.isSome = true) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkedParametersLog os.profile a.b cur rest.Log ++
        (decodeRejectLog os.profile a.b).map Observation.step) s t ∧ Rejected a t malformed := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [if_pos seen] at after
  obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a rest)
    after.loop.scan.exit after.loop.scan.outside
  exact ⟨_,init.append err,reject⟩

theorem firstParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) (fresh : q.params = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkedParametersLog os.profile a.b cur rest.Log ++
        (markLog a.b).map Observation.step) s t ∧
      LoopAt a t 132 (endOf (cur+4) payload) xs (remember q payload) (cur+4) := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [fresh,if_neg (by decide)] at after
  obtain ⟨t,step,done⟩ := saveParameters e (decodedChildren a rest) after fresh
  exact ⟨_,init.append step,done⟩

end Quic.OnEE.ARM64
