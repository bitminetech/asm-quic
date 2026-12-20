import Proofs.QuicOnClientHelloRISCV64Gate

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

structure Rejected (a : Invocation) (t : RAMMachine) (code : Nat) : Prop where
  abi : restores a t
  status : HasWord t 10 (BitVec.ofNat 64 code)
  kept : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a t)

def decodeRejectLog (b : Buffers) :=
  decodeErrorLog b ++ restoreLog b

theorem decodeReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 1412) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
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
    (h : ExitAt l a s 1436) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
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
    (h : ExitAt l a s 1446) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((missingRejectLog a.b).map Observation.step) s t ∧
      Rejected a t 365 := by
  obtain ⟨u,err,ready,status,mem⟩ := missingError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [missingRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def illegalRejectLog (b : Buffers) :=
  illegalErrorLog b ++ restoreLog b

theorem illegalReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 1418) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((illegalRejectLog a.b).map Observation.step) s t ∧
      Rejected a t 303 := by
  obtain ⟨u,err,ready,status,mem⟩ := illegalError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [illegalRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def versionRejectLog (b : Buffers) :=
  versionErrorLog b ++ restoreLog b

theorem versionReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 1424) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((versionRejectLog a.b).map Observation.step) s t ∧
      Rejected a t 326 := by
  obtain ⟨u,err,ready,status,mem⟩ := versionError e c h
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  rw [versionRejectLog,List.map_append]
  refine ⟨_,err.append finish,abi,result,?_⟩
  rw [same,mem]
  exact keep

def handshakeRejectLog (b : Buffers) :=
  handshakeErrorLog b ++ restoreLog b

theorem handshakeReject (e : Loaded l a) (c : Children RAMMachine)
    (h : ExitAt l a s 1430) (keep : Unpublished .linuxRV a.b (bytes a a.initial) (bytes a s)) :
    ∃ t, Route engine .linuxRV a.b c ((handshakeRejectLog a.b).map Observation.step) s t ∧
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

end Quic.OnClientHello.RISCV64
