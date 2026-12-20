import Proofs.QuicOnEEARM64Dispatch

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
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def classifyLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  extensionLog p b cur α ++ (protocolTagLog b).map Observation.step ++
    (parametersTagLog b).map Observation.step

theorem classify (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) (other : tag ≠ 16) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (classifyLog os.profile a.b cur rest.Log) s t ∧
      PayloadAt a t (if tag ≠ 57 then 132 else 440) (cur+4) payload xs q mark tag := by
  obtain ⟨u,init,atValue⟩ := readExtension e z rest h read
  obtain ⟨w,test,atNext⟩ := protocolTag e (decodedChildren a rest) atValue (tagBound read)
  rw [if_pos other] at atNext
  obtain ⟨t,check,done⟩ := parametersTag e (decodedChildren a rest) atNext (tagBound read)
  exact ⟨_,(init.append test).append check,done⟩

theorem ignoredExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) (other : tag ≠ 16) (unknown : tag ≠ 57) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (classifyLog os.profile a.b cur rest.Log) s t ∧
      LoopAt a t 132 (endOf (cur+4) payload) xs q mark := by
  obtain ⟨t,run,done⟩ := classify e z rest h read other
  rw [if_pos unknown] at done
  exact ⟨_,run,done.loop⟩

theorem parametersExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (classifyLog os.profile a.b cur rest.Log) s t ∧
      PayloadAt a t 440 (cur+4) payload xs q mark 57 := by
  exact classify e z rest h read (by decide)

def protocolLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  extensionLog p b cur α ++ (protocolTagLog b).map Observation.step ++
    (protocolSizeLog b).map Observation.step

theorem protocolExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (protocolLog os.profile a.b cur rest.Log) s t ∧
      PayloadAt a t (if payload.length ≠ 9 then 492 else 344) (cur+4) payload xs q mark 16 := by
  obtain ⟨u,init,atValue⟩ := readExtension e z rest h read
  obtain ⟨w,test,atNext⟩ := protocolTag e (decodedChildren a rest) atValue (tagBound read)
  rw [if_neg (by decide)] at atNext
  obtain ⟨t,check,done⟩ := protocolSize e (decodedChildren a rest) atNext
  exact ⟨_,(init.append test).append check,done⟩

theorem badProtocolSize (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (bad : payload.length ≠ 9) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (protocolLog os.profile a.b cur rest.Log ++ (alpnRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t noALPN := by
  obtain ⟨u,init,after⟩ := protocolExtension e z rest h read
  rw [if_pos bad] at after
  obtain ⟨t,err,reject⟩ := alpnReject e (decodedChildren a rest)
    after.loop.scan.exit after.loop.scan.outside
  exact ⟨_,init.append err,reject⟩

end Quic.OnEE.ARM64
