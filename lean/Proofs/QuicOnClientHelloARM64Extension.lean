import Proofs.QuicOnClientHelloARM64AdvancePayload

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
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
open Quic.OnEE (extension extension_span malformed)
variable {q : Offers} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def extensionLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  extensionHeaderLog p b cur α ++ (payloadFitLog b).map Observation.step ++ (payloadAdvanceLog b).map Observation.step

theorem readExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 660 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (extensionLog os.profile a.b cur rest.Log) s t ∧
      PayloadAt a t 856 (cur+4) payload xs q mark tag := by
  obtain ⟨a0,a1,b0,b1,rfl,key,size⟩ := extension_span read
  obtain ⟨u,first,atValue,tagged⟩ := readHeader e z rest h key size
  obtain ⟨w,fit,checked,held⟩ := fitPayload e (decodedChildren a rest) atValue tagged
  rw [if_neg (by simp)] at checked
  obtain ⟨t,step,done⟩ := advancePayload (payload := payload) (xs := xs) e (decodedChildren a rest) checked held
  exact ⟨_,(first.append fit).append step,done⟩

def malformedLog (p : Profile) (b : Buffers) (cur : Address) (size : Nat) (α : Type) :
    List (Observation (Sum (List Quic.Rd16.TraceEvent) α)) :=
  if size < 2 then (shortTagLog p b).map Observation.step
  else if size < 4 then readTagLog p b cur α ++ (shortLengthLog p b).map Observation.step
  else extensionHeaderLog p b cur α ++ (payloadFitLog b).map Observation.step ++
    (decodeRejectLog p b).map Observation.step

theorem malformedExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 660 cur wire q mark)
    (live : wire ≠ []) (invalid : extension wire = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (malformedLog os.profile a.b cur wire.length rest.Log) s t ∧ Rejected a t malformed := by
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

end Quic.OnClientHello.ARM64
