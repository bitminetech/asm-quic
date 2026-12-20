import Proofs.QuicOnClientHelloRISCV64AdvancePayload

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
open Quic.OnEE (extension extension_span malformed)
variable {q : Offers} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def extensionLog (b : Buffers) (cur : Address) (α : Type) :=
  extensionHeaderLog b cur α ++ (payloadFitLog b).map Observation.step ++ (payloadAdvanceLog b).map Observation.step

theorem readExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (extensionLog a.b cur rest.Log) s t ∧
      PayloadAt l a t 592 (cur+4) payload xs q mark tag := by
  obtain ⟨a0,a1,b0,b1,rfl,key,size⟩ := extension_span read
  obtain ⟨u,first,atValue,tagged⟩ := readHeader e z rest h key size
  obtain ⟨w,fit,checked,held⟩ := fitPayload e (decodedChildren a rest) atValue tagged
  rw [if_neg (by simp)] at checked
  obtain ⟨t,step,done⟩ := advancePayload (payload := payload) (xs := xs) e (decodedChildren a rest) checked held
  exact ⟨_,(first.append fit).append step,done⟩

def malformedLog (b : Buffers) (cur : Address) (size : Nat) (α : Type) :
    List (Observation (Sum (List Quic.Rd16.TraceEvent) α)) :=
  if size < 2 then (shortTagLog b).map Observation.step
  else if size < 4 then readTagLog b cur α ++ (shortLengthLog b).map Observation.step
  else extensionHeaderLog b cur α ++ (payloadFitLog b).map Observation.step ++
    (decodeRejectLog b).map Observation.step

theorem malformedExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (live : wire ≠ []) (invalid : extension wire = none) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (malformedLog a.b cur wire.length rest.Log) s t ∧ Rejected a t malformed := by
  unfold malformedLog
  split
  · exact shortTag e (decodedChildren a rest) h live (by assumption)
  next long =>
    match wire with
    | [] | [_] => simp at long
    | a0::a1::tail =>
      let key := EthLib.Base.ByteOrder.ofBE [a0,a1]
      have tagRead : Rd16.reference 2 a0 a1 = some key := rfl
      split
      next short =>
        obtain ⟨u,first,atKey⟩ := readTag e z rest h tagRead
        obtain ⟨t,err,reject⟩ := shortLength e (decodedChildren a rest) atKey
          (by simp only [List.length_cons] at short;omega)
        exact ⟨_,first.append err,reject⟩
      next full =>
        match tail with
        | [] | [_] => simp at full
        | b0::b1::body =>
          let n := EthLib.Base.ByteOrder.ofBE [b0,b1]
          have size : Rd16.reference 2 b0 b1 = some n := rfl
          have large : body.length < n := by
            apply Nat.lt_of_not_ge
            intro ok
            simp [OnEE.extension,OnEE.word,tagRead,size,guard,ok] at invalid
          obtain ⟨u,first,atValue,tagged⟩ := readHeader e z rest h tagRead size
          obtain ⟨w,fit,checked,_⟩ := fitPayload e (decodedChildren a rest) atValue tagged
          rw [if_pos large] at checked
          obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a rest)
            checked.scan.exit checked.scan.outside
          exact ⟨_,(first.append fit).append err,reject⟩

end Quic.OnClientHello.RISCV64
