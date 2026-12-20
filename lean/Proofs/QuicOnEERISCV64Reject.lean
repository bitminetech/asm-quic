import Proofs.QuicOnEERISCV64Flags

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address}

structure Rejected (a : Invocation) (t : RAMMachine) (code : Nat) : Prop where
  abi : restores a t
  status : HasWord t 10 (BitVec.ofNat 64 code)
  kept : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a t)

def decodeRejectLog (b : Buffers) :=
  decodeErrorLog b ++ restoreLog b

theorem decodeReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 340) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((decodeRejectLog a.b).map Observation.step) s t ∧
      Rejected a t 306 := by
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [decodeRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def alpnRejectLog (b : Buffers) :=
  alpnErrorLog b ++ restoreLog b

theorem alpnReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 346) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((alpnRejectLog a.b).map Observation.step) s t ∧
      Rejected a t 376 := by
  obtain ⟨u,err,ready,status,mem⟩ := alpnError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [alpnRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def missingRejectLog (b : Buffers) :=
  missingErrorLog b ++ restoreLog b

theorem missingReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 352) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((missingRejectLog a.b).map Observation.step) s t ∧
      Rejected a t 365 := by
  obtain ⟨u,err,ready,status,mem⟩ := missingError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [missingRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def noProtocolLog (b : Buffers) :=
  gateLog b ++ checkProtocolLog b ++ alpnRejectLog b

def finishedLog (b : Buffers) :=
  gateLog b ++ checkProtocolLog b ++ checkParametersLog b

theorem noProtocol (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 96 cur [] q mark) (absent : q.negotiated = false) :
    ∃ t, Route engine .linuxRV a.b c ((noProtocolLog a.b).map Observation.step) s t ∧
      Rejected a t noALPN := by
  obtain ⟨u,leave,last⟩ := gate e c h
  rw [if_pos rfl] at last
  obtain ⟨w,check,after⟩ := checkProtocol e c last.scan
  rw [absent,if_neg (by decide)] at after
  obtain ⟨t,err,reject⟩ := alpnReject e c after.exit after.outside
  rw [noProtocolLog,List.map_append,List.map_append]
  exact ⟨_,(leave.append check).append err,reject⟩

theorem finished (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 96 cur [] q mark) (alpn : q.negotiated = true) :
    ∃ t, Route engine .linuxRV a.b c ((finishedLog a.b).map Observation.step) s t ∧
      ScanAt l a t (if q.params.isSome then 330 else 352) q mark := by
  obtain ⟨u,leave,last⟩ := gate e c h
  rw [if_pos rfl] at last
  obtain ⟨w,check,after⟩ := checkProtocol e c last.scan
  rw [if_pos alpn] at after
  obtain ⟨t,params,done⟩ := checkParameters e c after
  rw [finishedLog,List.map_append,List.map_append]
  exact ⟨_,(leave.append check).append params,done⟩

def noParametersLog (b : Buffers) :=
  finishedLog b ++ missingRejectLog b

theorem noParameters (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 96 cur [] q mark) (alpn : q.negotiated = true) (absent : q.params = none) :
    ∃ t, Route engine .linuxRV a.b c ((noParametersLog a.b).map Observation.step) s t ∧
      Rejected a t missing := by
  obtain ⟨u,leave,last⟩ := finished e c h alpn
  rw [absent,if_neg (by decide)] at last
  obtain ⟨t,err,reject⟩ := missingReject e c last.exit last.outside
  rw [noParametersLog,List.map_append]
  exact ⟨_,leave.append err,reject⟩

end Quic.OnEE.RISCV64
