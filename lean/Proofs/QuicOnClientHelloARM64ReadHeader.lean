import Proofs.QuicOnClientHelloARM64TagStore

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
open Quic.OnEE (malformed)
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag n : Nat} {hi lo : UInt8}

def beforeTagLog (p : Profile) (b : Buffers) :=
  gateLog b ++ positionTagLog b

theorem beforeTag (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 660 cur xs q mark) (live : xs ≠ []) :
    ∃ t, Route engine os.profile a.b c ((beforeTagLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes t.mem) cur xs := by
  obtain ⟨u,next,atTag⟩ := gate e c h
  rw [if_neg live] at atTag
  obtain ⟨t,position,ready⟩ := positionTag e c atTag
  rw [beforeTagLog,List.map_append]
  exact ⟨_,next.append position,ready⟩

def shortTagLog (p : Profile) (b : Buffers) :=
  beforeTagLog p b ++ shortFieldLog .tag p b

theorem shortTag (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 660 cur xs q mark) (live : xs ≠ []) (short : xs.length < 2) :
    ∃ t, Route engine os.profile a.b c ((shortTagLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,input⟩ := beforeTag e c h live
  obtain ⟨t,err,reject⟩ := shortField .tag e c ready input short
  rw [shortTagLog,List.map_append]
  exact ⟨_,pre.append err,reject⟩

def readTagLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (beforeTagLog p b).map Observation.step ++ safeLog .tag p b cur α

theorem readTag (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 660 cur (hi::lo::xs) q mark) (read : Rd16.reference 2 hi lo = some tag) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (readTagLog os.profile a.b cur rest.Log) s t ∧
      ValueAt a t 752 (cur+2) xs q mark tag := by
  obtain ⟨u,pre,ready,input⟩ := beforeTag e (decodedChildren a rest) h (by simp)
  obtain ⟨t,run,done,_⟩ := safeField .tag e z rest ready input read
  exact ⟨_,pre.append run,done⟩

def beforeLengthLog (p : Profile) (b : Buffers) :=
  positionLengthLog p b

theorem beforeLength (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 752 cur xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((beforeLengthLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .length) cur q mark ∧ Span a.b (bytes t.mem) cur xs ∧
      TagAt a t tag := by
  exact positionLength e c h

def shortLengthLog (p : Profile) (b : Buffers) :=
  beforeLengthLog p b ++ shortFieldLog .length p b

theorem shortLength (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 752 cur xs q mark tag) (short : xs.length < 2) :
    ∃ t, Route engine os.profile a.b c ((shortLengthLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,input,_⟩ := beforeLength e c h
  obtain ⟨t,err,reject⟩ := shortField .length e c ready input short
  rw [shortLengthLog,List.map_append]
  exact ⟨_,pre.append err,reject⟩

def readLengthLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (beforeLengthLog p b).map Observation.step ++ safeLog .length p b cur α

theorem readLength (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : ValueAt a s 752 cur (hi::lo::xs) q mark tag) (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (readLengthLog os.profile a.b cur rest.Log) s t ∧
      ValueAt a t 836 (cur+2) xs q mark n ∧ TagAt a t tag := by
  obtain ⟨u,pre,ready,input,held⟩ := beforeLength e (decodedChildren a rest) h
  obtain ⟨t,run,done,keep⟩ := safeField .length e z rest ready input read
  exact ⟨_,pre.append run,done,keep _ held⟩

def extensionHeaderLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  readTagLog p b cur α ++ readLengthLog p b (cur+2) α

theorem readHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    {a0 a1 b0 b1 : UInt8}
    (h : LoopAt a s 660 cur (a0::a1::b0::b1::xs) q mark)
    (key : Rd16.reference 2 a0 a1 = some tag) (size : Rd16.reference 2 b0 b1 = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (extensionHeaderLog os.profile a.b cur rest.Log) s t ∧
      ValueAt a t 836 (cur+4) xs q mark n ∧ TagAt a t tag := by
  obtain ⟨u,first,atKey⟩ := readTag e z rest h key
  obtain ⟨t,second,atValue,held⟩ := readLength e z rest atKey size
  rw [BitVec.add_assoc] at atValue
  exact ⟨_,first.append second,atValue,held⟩

end Quic.OnClientHello.ARM64
