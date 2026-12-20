import Proofs.QuicOnClientHelloX86KeyStore

namespace Quic.OnClientHello.X86_64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)

def beforeKeySizeLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  elementLog .shares p b cur α ++ (keyStoreLog p b).map Observation.step

theorem beforeKeySize (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : EntriesAt a s (loopPC .shares) cur last (hi::lo::xs) ys q mark) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (beforeKeySizeLog os.profile a.b cur rest.Log) s t ∧
      FieldAt a t (guardOffset .shareLength) (cur+2) last q mark ∧
      Window a.b (bytes t.mem) (cur+2) last xs ys ∧
      t.regs.r12 = last ∧ wordAt (bytes t.mem) (cell os.profile a.b 16) = last ∧
      TagAt a t (suiteCode hi lo) := by
  obtain ⟨u,pre,ready⟩ := readElement .shares e z rest h
  obtain ⟨t,step,done⟩ := keyStore e (decodedChildren a rest) ready
  exact ⟨t,pre.append step,done⟩

def shortKeySizeLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  beforeKeySizeLog p b cur α ++ (shortFieldLog .shareLength p b).map Observation.step

theorem shortKeySize (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : EntriesAt a s (loopPC .shares) cur last (hi::lo::xs) ys q mark)
    (small : xs.length < 2) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (shortKeySizeLog os.profile a.b cur rest.Log) s t ∧ Rejected a t malformed := by
  obtain ⟨u,pre,ready,input,_⟩ := beforeKeySize e z rest h
  obtain ⟨t,step,done⟩ := shortField .shareLength e (decodedChildren a rest) ready input small
  exact ⟨t,pre.append step,done⟩

def keyHeaderLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  beforeKeySizeLog p b cur α ++ safeLog .shareLength p b (cur+2) α

theorem keyHeader (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    {c d : UInt8}
    (h : EntriesAt a s (loopPC .shares) cur last (hi::lo::c::d::xs) ys q mark) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (keyHeaderLog os.profile a.b cur rest.Log) s t ∧
      ElementAt a t (afterField .shareLength) (cur+4) last xs ys q mark (suiteCode c d) ∧
      TagAt a t (suiteCode hi lo) := by
  obtain ⟨u,pre,ready,input,limit,ptr,tag⟩ := beforeKeySize e z rest h
  obtain ⟨t,step,done,kept,tagged⟩ := safeField .shareLength e z rest ready input limit
    (show Rd16.reference 2 c d = some (suiteCode c d) from rfl)
  rw [show cur+4 = cur+2+2 by rw [BitVec.add_assoc];rfl]
  exact ⟨t,pre.append step,⟨done,kept ptr⟩,tagged _ tag⟩

end Quic.OnClientHello.X86_64.Inner
