import Proofs.QuicOnClientHelloRISCV64KeyStore

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)

def beforeKeySizeLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  elementLog .shares p b cur α ++ (keyStoreLog p b).map Observation.step

theorem beforeKeySize (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : EntriesAt l a s (loopPC .shares) cur last (hi::lo::xs) ys q mark) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (beforeKeySizeLog .linuxRV a.b cur rest.Log) s t ∧
      FieldAt l a t (guardOffset .shareLength) (cur+2) last q mark ∧
      Window a.b (bytes a t) (cur+2) last xs ys ∧
      HasWord t 19 last ∧ HasWord t 23 last ∧
      TagAt a t (suiteCode hi lo) := by
  obtain ⟨u,pre,ready⟩ := readElement .shares e z rest h
  obtain ⟨t,step,done⟩ := keyStore e (decodedChildren a rest) ready
  exact ⟨t,pre.append step,done⟩

def shortKeySizeLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  beforeKeySizeLog p b cur α ++ (shortFieldLog .shareLength b).map Observation.step

theorem shortKeySize (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : EntriesAt l a s (loopPC .shares) cur last (hi::lo::xs) ys q mark)
    (small : xs.length < 2) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (shortKeySizeLog .linuxRV a.b cur rest.Log) s t ∧ Rejected a t malformed := by
  obtain ⟨u,pre,ready,input,_⟩ := beforeKeySize e z rest h
  obtain ⟨t,step,done⟩ := shortField .shareLength e (decodedChildren a rest) ready input small
  exact ⟨t,pre.append step,done⟩

def keyHeaderLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  beforeKeySizeLog p b cur α ++ safeLog .shareLength b (cur+2) α

theorem keyHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    {c d : UInt8}
    (h : EntriesAt l a s (loopPC .shares) cur last (hi::lo::c::d::xs) ys q mark) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (keyHeaderLog .linuxRV a.b cur rest.Log) s t ∧
      ElementAt l a t (afterField .shareLength) (cur+4) last xs ys q mark (suiteCode c d) ∧
      TagAt a t (suiteCode hi lo) := by
  obtain ⟨u,pre,ready,input,limit,ptr,tag⟩ := beforeKeySize e z rest h
  obtain ⟨t,step,done,kept,tagged⟩ := safeField .shareLength e z rest ready input limit
    (show Rd16.reference 2 c d = some (suiteCode c d) from rfl)
  rw [show cur+4 = cur+2+2 by rw [BitVec.add_assoc];rfl]
  exact ⟨t,pre.append step,⟨done,kept ptr⟩,tagged _ tag⟩

end Quic.OnClientHello.RISCV64.Inner
