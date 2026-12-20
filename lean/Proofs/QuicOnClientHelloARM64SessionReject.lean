import Proofs.QuicOnClientHelloSessionRef
import Proofs.QuicOnClientHelloARM64Short
import Proofs.QuicOnClientHelloARM64SessionTest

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

def checkedSessionLog (p : Profile) (b : Buffers) (α : Type) :=
  lengthLog p b α ++ (zeroLog b).map Observation.step

theorem checkSessionLength (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (n,ys)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (checkedSessionLog os.profile a.b rest.Log) a.initial t ∧
      SessionLengthAt a t ys (if n = 0 then 216 else 2012) := by
  obtain ⟨s,start,h,value⟩ := readSessionLength e z y rest field sid
  obtain ⟨_,_,_,bound⟩ := byte_read sid
  obtain ⟨t,run,done⟩ := checkZero e (decodedChildren a (Octet.decodedChildren a rest)) h value bound
  exact ⟨_,start.append run,done⟩

def nonemptySessionLog (p : Profile) (b : Buffers) (α : Type) :=
  checkedSessionLog p b α ++ (protocolErrorLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem nonemptySessionRun (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (n,ys))
    (bad : n ≠ 0) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) (nonemptySessionLog os.profile a.b rest.Log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 10 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (10,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head⟩ := checkSessionLength e z y rest field sid
  rw [if_neg bad] at head
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨u,err,ready,status,mem⟩ := protocolError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,nonemptySession field sid bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

end Quic.OnClientHello.ARM64
