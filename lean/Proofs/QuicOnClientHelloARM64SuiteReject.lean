import Proofs.QuicOnClientHelloARM64SuiteFit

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

open Quic.OnEE (word_read)

def checkedSuiteLog (p : Profile) (b : Buffers) (α : Type) :=
  suiteLengthLog p b α ++ (fitLog b).map Observation.step

theorem checkSuiteLength (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys)) (size : OnEE.word ys = some (n,body)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (checkedSuiteLog os.profile a.b rest.Log) a.initial t ∧ SuiteLengthAt a t body (if body.length < n then 1972 else 308) ∧
      reg t 21 = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
  obtain ⟨s,pre,h,value⟩ := readSuiteLength e z y rest field sid size
  obtain ⟨_,_,_,_,bound⟩ := word_read size
  obtain ⟨t,run,done⟩ := fitSuites e room (decodedChildren a (Octet.decodedChildren a rest)) h value bound
  exact ⟨_,pre.append run,done⟩

def longSuiteListLog (p : Profile) (b : Buffers) (α : Type) :=
  checkedSuiteLog p b α ++ (decodeErrorLog b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem longSuiteListRun (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire} (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (bad : body.length < n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) (longSuiteListLog os.profile a.b rest.Log) a.initial t ∧
      First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head,_⟩ := checkSuiteLength e room z y rest field sid size
  rw [if_pos bad] at head
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨t,?_,first.1,first.2,abi,result,longSuiteList field sid size bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

end Quic.OnClientHello.ARM64
