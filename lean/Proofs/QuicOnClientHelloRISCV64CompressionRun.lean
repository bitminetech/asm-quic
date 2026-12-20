import Proofs.QuicOnClientHelloRISCV64Methods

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

def afterSuites (b : Buffers) (n : Nat) (body : Wire) (α : Type) :=
  suitesLog b (body.take n) α ++
    compressionLog b (b.start+2+32+1+2 + BitVec.ofNat 64 n) α (body.drop n)

theorem throughCompression (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fits : n ≤ body.length)
    {suites : List Nat} (values : pairs (body.take n) = some suites)
 :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (afterSuites a.b n body rest.Log) a.initial t ∧
      CompressionResult l a t (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
        (cipherMask 0 suites) (compression (body.drop n)) := by
  obtain ⟨s,init,head⟩ := scanSuites e room z y rest field sid size fits
  rw [values,SuiteResult] at head
  obtain ⟨t,check,result⟩ := checkCompression e y rest head
  exact ⟨_,init.append check,result⟩

def prefixErrorLog (b : Buffers) (code : Nat) :=
  (if code = 306 then decodeErrorLog b else illegalErrorLog b) ++ restoreLog b

theorem PrefixFailure.finish {code : Nat} (h : PrefixFailure l a s code)
    (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((prefixErrorLog a.b code).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 (BitVec.ofNat 64 code) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  rcases h.known with same|same
  · subst code
    obtain ⟨u,err,ready,status,mem⟩ := decodeError e c h.exit
    obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
    refine ⟨t,?_,abi,result,?_⟩
    · rw [prefixErrorLog,List.map_append]
      exact err.append finish
    · rw [same,mem]
      exact h.outside
  · subst code
    obtain ⟨u,err,ready,status,mem⟩ := illegalError e c h.exit
    obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
    refine ⟨t,?_,abi,result,?_⟩
    · rw [prefixErrorLog,List.map_append]
      exact err.append finish
    · rw [same,mem]
      exact h.outside

theorem compressionErrorRun (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a a.initial)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fits : n ≤ body.length)
    {suites : List Nat} (values : pairs (body.take n) = some suites)

    {code : Nat} (bad : compression (body.drop n) = .error code) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (afterSuites a.b n body rest.Log ++ (prefixErrorLog a.b code).map Observation.step) a.initial t ∧
      First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 (BitVec.ofNat 64 code) ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (code,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨s,init,head⟩ := throughCompression e room z y rest field sid size fits values
  rw [bad,CompressionResult] at head
  obtain ⟨t,post,abi,status,mem⟩ := head.finish e (decodedChildren a (Octet.decodedChildren a rest))
  have run := init.append post
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨_,run,first.1,first.2,abi,status,?_,mem⟩
  intro ctx retry prior
  rw [reference,prepare,parseAfterSuites field sid size fits values,bad]
  rfl

end Quic.OnClientHello.RISCV64
