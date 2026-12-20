import Proofs.QuicOnClientHelloX86Mark

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {wire payload xs : Wire}

def checkedParametersLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  arriveLog p b cur 57 α ++ (duplicateLog p b).map Observation.step

theorem checkDuplicate (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : LoopAt a s 823 cur wire q mark)
    (read : OnEE.extension wire = some (57,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (checkedParametersLog os.profile a.b cur rest.Log) s t ∧
      MarkAt a t (if q.params.isSome then 2464 else 2292) (cur+4) payload xs q mark := by
  obtain ⟨u,init,atValue⟩ := arriveExtension e z rest h read
  obtain ⟨t,test,done⟩ := duplicate e (decodedChildren a rest) atValue
  exact ⟨_,init.append test,done⟩

theorem repeatParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : LoopAt a s 823 cur wire q mark)
    (read : OnEE.extension wire = some (57,payload,xs)) (seen : q.params.isSome = true) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkedParametersLog os.profile a.b cur rest.Log ++
        (decodeRejectLog os.profile a.b).map Observation.step) s t ∧ Rejected a t OnEE.malformed := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [if_pos seen] at after
  obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a rest)
    after.loop.scan.exit after.loop.scan.outside
  exact ⟨_,init.append err,reject⟩

theorem firstParameters (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : LoopAt a s 823 cur wire q mark)
    (read : OnEE.extension wire = some (57,payload,xs)) (fresh : q.params = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (checkedParametersLog os.profile a.b cur rest.Log ++
        (saveParamsLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 823 (endOf (cur+4) payload) xs (remember q payload) (cur+4) := by
  obtain ⟨u,init,after⟩ := checkDuplicate e z rest h read
  rw [fresh,if_neg (by decide)] at after
  obtain ⟨t,step,done⟩ := saveParameters e (decodedChildren a rest) after fresh
  exact ⟨_,init.append step,done⟩

theorem parametersCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (count : α → Nat) :
    cost (wordCharge count) (checkedParametersLog p b cur α) ≤ 162 := by
  rw [checkedParametersLog,costAppend,costSteps]
  have := arriveCost p b cur 57 count
  have : (duplicateLog p b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  omega

end Quic.OnClientHello.X86_64
