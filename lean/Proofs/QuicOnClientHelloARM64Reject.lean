import Proofs.QuicOnClientHelloARM64Gate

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

structure Rejected (a : Invocation os) (t : Arm64.State) (code : Nat) : Prop where
  abi : restores a t
  status : reg t 0 = BitVec.ofNat 64 code
  kept : Unpublished os.profile a.b (bytes a.initial.mem) (bytes t.mem)

def decodeRejectLog (p : Profile) (b : Buffers) :=
  decodeErrorLog b ++ restoreLog p b

theorem decodeReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 1972) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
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
    (h : ExitAt a s 2004) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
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
    (h : ExitAt a s 2020) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((missingRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 365 := by
  obtain ⟨u,err,ready,status,mem⟩ := missingError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [missingRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def illegalRejectLog (p : Profile) (b : Buffers) :=
  illegalErrorLog b ++ restoreLog p b

theorem illegalReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 1980) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((illegalRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 303 := by
  obtain ⟨u,err,ready,status,mem⟩ := illegalError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [illegalRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def versionRejectLog (p : Profile) (b : Buffers) :=
  versionErrorLog b ++ restoreLog p b

theorem versionReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 1988) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((versionRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 326 := by
  obtain ⟨u,err,ready,status,mem⟩ := versionError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [versionRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def handshakeRejectLog (p : Profile) (b : Buffers) :=
  handshakeErrorLog b ++ restoreLog p b

theorem handshakeReject (e : Loaded l a) (c : Children Arm64.State)
    (h : ExitAt a s 1996) (keep : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)) :
    ∃ t, Route engine os.profile a.b c ((handshakeRejectLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t 296 := by
  obtain ⟨u,err,ready,status,mem⟩ := handshakeError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [handshakeRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

inductive ExtensionField where
  | tag
  | length
  deriving DecidableEq

def ExtensionField.reader : ExtensionField → Field
  | .tag => .tag
  | .length => .length

end Quic.OnClientHello.ARM64
