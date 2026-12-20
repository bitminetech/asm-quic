import Proofs.QuicOnClientHelloRISCV64TagStore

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
open Quic.OnEE (malformed)
variable {q : Offers} {mark cur : Address} {xs : Wire} {tag n : Nat} {hi lo : UInt8}

def beforeTagLog (b : Buffers) :=
  gateLog b ++ positionTagLog b

theorem beforeTag (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 458 cur xs q mark) (live : xs ≠ []) :
    ∃ t, Route engine .linuxRV a.b c ((beforeTagLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes a t) cur xs := by
  obtain ⟨u,next,atTag⟩ := gate e c h
  rw [if_neg live] at atTag
  obtain ⟨t,position,ready⟩ := positionTag e c atTag
  rw [beforeTagLog,List.map_append]
  exact ⟨_,next.append position,ready⟩

def shortTagLog (b : Buffers) :=
  beforeTagLog b ++ shortFieldLog .tag b

theorem shortTag (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 458 cur xs q mark) (live : xs ≠ []) (short : xs.length < 2) :
    ∃ t, Route engine .linuxRV a.b c ((shortTagLog a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,input⟩ := beforeTag e c h live
  obtain ⟨t,err,reject⟩ := shortField .tag e c ready input short
  rw [shortTagLog,List.map_append]
  exact ⟨_,pre.append err,reject⟩

def readTagLog (b : Buffers) (cur : Address) (α : Type) :=
  (beforeTagLog b).map Observation.step ++ safeLog .tag b cur α

theorem readTag (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur (hi::lo::xs) q mark) (read : Rd16.reference 2 hi lo = some tag) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (readTagLog a.b cur rest.Log) s t ∧
      ValueAt l a t 520 (cur+2) xs q mark tag := by
  obtain ⟨u,pre,ready,input⟩ := beforeTag e (decodedChildren a rest) h (by simp)
  obtain ⟨t,run,done,_⟩ := safeField .tag e z rest ready input read
  exact ⟨_,pre.append run,done⟩

def beforeLengthLog (b : Buffers) :=
  positionLengthLog b

theorem beforeLength (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 520 cur xs q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((beforeLengthLog a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset .length) cur q mark ∧ Span a.b (bytes a t) cur xs ∧
      TagAt a t tag := by
  exact positionLength e c h

def shortLengthLog (b : Buffers) :=
  beforeLengthLog b ++ shortFieldLog .length b

theorem shortLength (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 520 cur xs q mark tag) (short : xs.length < 2) :
    ∃ t, Route engine .linuxRV a.b c ((shortLengthLog a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,input,_⟩ := beforeLength e c h
  obtain ⟨t,err,reject⟩ := shortField .length e c ready input short
  rw [shortLengthLog,List.map_append]
  exact ⟨_,pre.append err,reject⟩

def readLengthLog (b : Buffers) (cur : Address) (α : Type) :=
  (beforeLengthLog b).map Observation.step ++ safeLog .length b cur α

theorem readLength (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : ValueAt l a s 520 cur (hi::lo::xs) q mark tag) (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (readLengthLog a.b cur rest.Log) s t ∧
      ValueAt l a t 578 (cur+2) xs q mark n ∧ TagAt a t tag := by
  obtain ⟨u,pre,ready,input,held⟩ := beforeLength e (decodedChildren a rest) h
  obtain ⟨t,run,done,keep⟩ := safeField .length e z rest ready input read
  exact ⟨_,pre.append run,done,keep _ held⟩

def extensionHeaderLog (b : Buffers) (cur : Address) (α : Type) :=
  readTagLog b cur α ++ readLengthLog b (cur+2) α

theorem readHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {a0 a1 b0 b1 : UInt8}
    (h : LoopAt l a s 458 cur (a0::a1::b0::b1::xs) q mark)
    (key : Rd16.reference 2 a0 a1 = some tag) (size : Rd16.reference 2 b0 b1 = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (extensionHeaderLog a.b cur rest.Log) s t ∧
      ValueAt l a t 578 (cur+4) xs q mark n ∧ TagAt a t tag := by
  obtain ⟨u,first,atKey⟩ := readTag e z rest h key
  obtain ⟨t,second,atValue,held⟩ := readLength e z rest atKey size
  rw [BitVec.add_assoc] at atValue
  exact ⟨_,first.append second,atValue,held⟩

end Quic.OnClientHello.RISCV64
