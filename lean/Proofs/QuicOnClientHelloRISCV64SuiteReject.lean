import Proofs.QuicOnClientHelloRISCV64SuiteFit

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

open Quic.OnEE (word_read)

def checkedSuiteLog (b : Buffers) (α : Type) :=
  suiteLengthLog b α ++ (fitLog b).map Observation.step

theorem checkSuiteLength (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys)) (size : OnEE.word ys = some (n,body)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (checkedSuiteLog a.b rest.Log) a.initial t ∧ SuiteLengthAt l a t body (if body.length < n then 1412 else 222) ∧
      HasWord t 19 (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
  obtain ⟨s,pre,h,value⟩ := readSuiteLength e z y rest field sid size
  obtain ⟨_,_,_,_,bound⟩ := word_read size
  obtain ⟨t,run,done⟩ := fitSuites e room (decodedChildren a (Octet.decodedChildren a rest)) h value bound
  exact ⟨_,pre.append run,done⟩

def longSuiteListLog (b : Buffers) (α : Type) :=
  checkedSuiteLog b α ++ (decodeErrorLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem longSuiteListRun (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys body : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (bad : body.length < n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) (longSuiteListLog a.b rest.Log) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨s,init,head,_⟩ := checkSuiteLength e room z y rest field sid size
  rw [if_pos bad] at head
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,?_,first.1,first.2,abi,result,longSuiteList field sid size bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

end Quic.OnClientHello.RISCV64
