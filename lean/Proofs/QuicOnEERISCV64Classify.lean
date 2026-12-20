import Proofs.QuicOnEERISCV64Dispatch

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
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def classifyLog (b : Buffers) (cur : Address) (α : Type) :=
  extensionLog b cur α ++ (protocolTagLog b).map Observation.step ++
    (parametersTagLog b).map Observation.step

theorem classify (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) (other : tag ≠ 16) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (classifyLog a.b cur rest.Log) s t ∧
      PayloadAt l a t (if tag ≠ 57 then 96 else 304) (cur+4) payload xs q mark tag := by
  obtain ⟨u,init,atValue⟩ := readExtension e z rest h read
  obtain ⟨w,test,atNext⟩ := protocolTag e (decodedChildren a rest) atValue (tagBound read)
  rw [if_pos other] at atNext
  obtain ⟨t,check,done⟩ := parametersTag e (decodedChildren a rest) atNext (tagBound read)
  exact ⟨_,(init.append test).append check,done⟩

theorem ignoredExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) (other : tag ≠ 16) (unknown : tag ≠ 57) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (classifyLog a.b cur rest.Log) s t ∧
      LoopAt l a t 96 (endOf (cur+4) payload) xs q mark := by
  obtain ⟨t,run,done⟩ := classify e z rest h read other
  rw [if_pos unknown] at done
  exact ⟨_,run,done.loop⟩

theorem parametersExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (57,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (classifyLog a.b cur rest.Log) s t ∧
      PayloadAt l a t 304 (cur+4) payload xs q mark 57 := by
  exact classify e z rest h read (by decide)

def protocolLog (b : Buffers) (cur : Address) (α : Type) :=
  extensionLog b cur α ++ (protocolTagLog b).map Observation.step ++
    (protocolSizeLog b).map Observation.step

theorem protocolExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (protocolLog a.b cur rest.Log) s t ∧
      PayloadAt l a t (if payload.length ≠ 9 then 346 else 238) (cur+4) payload xs q mark 16 := by
  obtain ⟨u,init,atValue⟩ := readExtension e z rest h read
  obtain ⟨w,test,atNext⟩ := protocolTag e (decodedChildren a rest) atValue (tagBound read)
  rw [if_neg (by decide)] at atNext
  obtain ⟨t,check,done⟩ := protocolSize e (decodedChildren a rest) atNext
  exact ⟨_,(init.append test).append check,done⟩

theorem badProtocolSize (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (bad : payload.length ≠ 9) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (protocolLog a.b cur rest.Log ++ (alpnRejectLog a.b).map Observation.step) s t ∧
      Rejected a t noALPN := by
  obtain ⟨u,init,after⟩ := protocolExtension e z rest h read
  rw [if_pos bad] at after
  obtain ⟨t,err,reject⟩ := alpnReject e (decodedChildren a rest)
    after.loop.scan.exit after.loop.scan.outside
  exact ⟨_,init.append err,reject⟩

end Quic.OnEE.RISCV64
