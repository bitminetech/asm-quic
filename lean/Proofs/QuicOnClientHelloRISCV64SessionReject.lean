import Proofs.QuicOnClientHelloSessionRef
import Proofs.QuicOnClientHelloRISCV64Short
import Proofs.QuicOnClientHelloRISCV64SessionTest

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

def checkedSessionLog (b : Buffers) (α : Type) :=
  lengthLog b α ++ (zeroLog b).map Observation.step

theorem checkSessionLength (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (n,ys)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (checkedSessionLog a.b rest.Log) a.initial t ∧
      SessionLengthAt l a t ys (if n = 0 then 158 else 1442) := by
  obtain ⟨s,start,h,value⟩ := readSessionLength e z y rest field sid
  obtain ⟨_,_,_,bound⟩ := byte_read sid
  obtain ⟨t,run,done⟩ := checkZero e (decodedChildren a (Octet.decodedChildren a rest)) h value bound
  exact ⟨_,start.append run,done⟩

def nonemptySessionLog (b : Buffers) (α : Type) :=
  checkedSessionLog b α ++ (protocolErrorLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem nonemptySessionRun (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys : Wire} (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (n,ys))
    (bad : n ≠ 0) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) (nonemptySessionLog a.b rest.Log) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 10 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (10,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨s,init,head⟩ := checkSessionLength e z y rest field sid
  rw [if_neg bad] at head
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨u,err,ready,status,mem⟩ := protocolError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,?_,first.1,first.2,abi,result,nonemptySession field sid bad,?_⟩
  · exact run
  · rw [same,mem]
    exact head.outside

end Quic.OnClientHello.RISCV64
