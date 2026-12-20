import Proofs.QuicOnClientHelloARM64Methods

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

def afterSuites (p : Profile) (b : Buffers) (n : Nat) (body : Wire) (α : Type) :=
  suitesLog p b (body.take n) α ++
    compressionLog p b (b.start+2+32+1+2 + BitVec.ofNat 64 n) α (body.drop n)

theorem throughCompression (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fits : n ≤ body.length)
    {suites : List Nat} (values : pairs (body.take n) = some suites)
 :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (afterSuites os.profile a.b n body rest.Log) a.initial t ∧
      CompressionResult a t (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
        (cipherMask 0 suites) (compression (body.drop n)) := by
  obtain ⟨s,init,head⟩ := scanSuites e room z y rest field sid size fits
  rw [values,SuiteResult] at head
  obtain ⟨t,check,result⟩ := checkCompression e y rest head
  exact ⟨_,init.append check,result⟩

def prefixErrorLog (p : Profile) (b : Buffers) (code : Nat) :=
  (if code = 306 then decodeErrorLog b else illegalErrorLog b) ++ restoreLog p b

theorem PrefixFailure.finish {code : Nat} (h : PrefixFailure a s code)
    (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((prefixErrorLog os.profile a.b code).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = BitVec.ofNat 64 code ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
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
    (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {n : Nat} {xs ys body : Wire}
    (field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) = some (771,xs))
    (sid : OnClientHello.byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fits : n ≤ body.length)
    {suites : List Nat} (values : pairs (body.take n) = some suites)

    {code : Nat} (bad : compression (body.drop n) = .error code) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (afterSuites os.profile a.b n body rest.Log ++ (prefixErrorLog os.profile a.b code).map Observation.step) a.initial t ∧
      First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial t ∧
      (∀ u, First engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest)) a.initial u → t = u) ∧
      restores a t ∧ reg t 0 = BitVec.ofNat 64 code ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a.initial.mem)) = (code,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        bytes t.mem v.toNat = bytes a.initial.mem v.toNat := by
  obtain ⟨s,init,head⟩ := throughCompression e room z y rest field sid size fits values
  rw [bad,CompressionResult] at head
  obtain ⟨t,post,abi,status,mem⟩ := head.finish e (decodedChildren a (Octet.decodedChildren a rest))
  have run := init.append post
  have first := run.complete e.geometry.separate deterministic (congrArg some abi.1)
  refine ⟨_,run,first.1,first.2,abi,status,?_,mem⟩
  intro ctx retry prior
  rw [reference,prepare,parseAfterSuites field sid size fits values,bad]
  rfl

end Quic.OnClientHello.ARM64
