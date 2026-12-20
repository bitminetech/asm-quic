import Proofs.QuicOnEEARM64Flags

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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
variable {q : Pending} {mark cur : Address}

structure Rejected (a : Invocation os) (t : Arm64.State) (code : Nat) : Prop where
  abi : restores a t
  status : reg t 0 = BitVec.ofNat 64 code
  kept : Unpublished os.profile a.b (bytes a.initial.mem) (bytes t.mem)

def decodeRejectLog (p : Profile) (b : Buffers) :=
  decodeErrorLog b ++ restoreLog p b

theorem decodeReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 484) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((decodeRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 306 := by
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [decodeRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def alpnRejectLog (p : Profile) (b : Buffers) :=
  alpnErrorLog b ++ restoreLog p b

theorem alpnReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 492) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((alpnRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 376 := by
  obtain ⟨u,err,ready,status,mem⟩ := alpnError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [alpnRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def missingRejectLog (p : Profile) (b : Buffers) :=
  missingErrorLog b ++ restoreLog p b

theorem missingReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 500) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((missingRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 365 := by
  obtain ⟨u,err,ready,status,mem⟩ := missingError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [missingRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def noProtocolLog (p : Profile) (b : Buffers) :=
  gateLog b ++ checkProtocolLog b ++ alpnRejectLog p b

def finishedLog (p : Profile) (b : Buffers) :=
  gateLog b ++ checkProtocolLog b ++ checkParametersLog b

theorem noProtocol (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 132 cur [] q mark) (absent : q.negotiated = false) :
    ∃ t, Route engine os.profile a.b c ((noProtocolLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t noALPN := by
  obtain ⟨u,leave,last⟩ := gate e c h
  rw [if_pos rfl] at last
  obtain ⟨w,check,after⟩ := checkProtocol e c last.scan
  rw [absent,if_neg (by decide)] at after
  obtain ⟨t,err,reject⟩ := alpnReject e c after.exit after.outside
  rw [noProtocolLog,List.map_append,List.map_append]
  exact ⟨_,(leave.append check).append err,reject⟩

theorem finished (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 132 cur [] q mark) (alpn : q.negotiated = true) :
    ∃ t, Route engine os.profile a.b c ((finishedLog os.profile a.b).map Observation.step) s t ∧
      ScanAt a t (if q.params.isSome then 468 else 500) q mark := by
  obtain ⟨u,leave,last⟩ := gate e c h
  rw [if_pos rfl] at last
  obtain ⟨w,check,after⟩ := checkProtocol e c last.scan
  rw [if_pos alpn] at after
  obtain ⟨t,params,done⟩ := checkParameters e c after
  rw [finishedLog,List.map_append,List.map_append]
  exact ⟨_,(leave.append check).append params,done⟩

def noParametersLog (p : Profile) (b : Buffers) :=
  finishedLog p b ++ missingRejectLog p b

theorem noParameters (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 132 cur [] q mark) (alpn : q.negotiated = true) (absent : q.params = none) :
    ∃ t, Route engine os.profile a.b c ((noParametersLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t missing := by
  obtain ⟨u,leave,last⟩ := finished e c h alpn
  rw [absent,if_neg (by decide)] at last
  obtain ⟨t,err,reject⟩ := missingReject e c last.exit last.outside
  rw [noParametersLog,List.map_append]
  exact ⟨_,leave.append err,reject⟩

end Quic.OnEE.ARM64
