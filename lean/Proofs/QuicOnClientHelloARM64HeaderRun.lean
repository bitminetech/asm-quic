import Proofs.QuicOnClientHelloFrontPublic
import Proofs.QuicOnClientHelloARM64HeaderLog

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

theorem headerRun (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    {path : HeaderPath} {decision : HeaderDecision}
    (plan : Front (incomingWire a.b (bytes a.initial.mem)) path decision) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (headerLog os.profile a.b rest.Log path) a.initial t ∧
      HeaderResult a t decision := by
  cases plan with
  | short small =>
    rw [incoming_size] at small
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := shortRun e (decodedChildren a (Octet.decodedChildren a rest)) small
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | version field bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := mismatchRun e z (Octet.decodedChildren a rest) field bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | random field bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := truncatedRun e z (Octet.decodedChildren a rest) field bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | session field sid bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := nonemptySessionRun e z y rest field sid bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | missingSize field sid bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := shortSuiteLengthRun e z y rest field sid bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | overlong field sid size bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := longSuiteListRun e room z y rest field sid size bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | odd field sid size fit bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := oddSuiteListRun e room z y rest field sid size fit bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | methods field sid size fit values bad =>
    obtain ⟨t,run,_,_,abi,value,ref,mem⟩ := compressionErrorRun e room z y rest field sid size fit values bad
    rw [headerLog]
    refine ⟨_,run,?_⟩
    rw [HeaderResult]
    exact ⟨abi,value,ref,mem⟩
  | block field sid size fit values good bad =>
    obtain ⟨s,pre,h⟩ := throughCompression e room z y rest field sid size fit values
    rw [good,CompressionResult] at h
    obtain ⟨u,read,done⟩ := checkBlock e z (Octet.decodedChildren a rest) h
    rw [bad,BlockResult] at done
    obtain ⟨t,post,abi,status,mem⟩ := done.finish e (decodedChildren a (Octet.decodedChildren a rest))
    rw [headerLog]
    refine ⟨t,(pre.append read).append post,?_⟩
    rw [HeaderResult]
    refine ⟨abi,status,?_,mem⟩
    intro ctx retry prior
    have fail : parse (incomingWire a.b (bytes a.initial.mem)) = .error 306 := by
      rw [parseAfterSuites field sid size fit values,good]
      simp [parseExtensions,OnClientHello.decode,bad,Bind.bind,Except.bind]
      rfl
    rw [reference,prepare,fail]
    rfl
  | ready head parsed => exact validHeader e room z y rest head parsed

end Quic.OnClientHello.ARM64
