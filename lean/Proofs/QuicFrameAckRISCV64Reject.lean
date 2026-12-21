import Proofs.QuicFrameAckRISCV64Walk
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def Failed (a : Invocation) (x : Packet) (out : Outcome) (t : RAMMachine) : Prop :=
  restores a t ∧ HasWord t 10 (0) ∧
  wordAt (bytes a t) a.b.result = cursor x.first out ∧
  wordAt (bytes a t) (a.b.result+8) = errorCode out ∧
  (∀ v : Address, a.b.state.Contains v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
  (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat)

def failedShort (b : Buffers) :=
  (truncLog b ++ (resultLog b ++ restoreLog b))

def failedRange (b : Buffers) :=
  (malformedLog b ++ (positionLog b ++ (resultLog b ++ restoreLog b)))

variable {x : Packet} {s : RAMMachine}

theorem Short.finish (h : Short l a x s) (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((failedShort a.b).map Observation.step) s t ∧
      Failed a x .truncated t := by
  obtain ⟨t,path,abi,status,out⟩ := truncated e (h.active.result h.bank.saved) c
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,path,abi,status,next,err,?_,?_⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (h.bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (h.bank.fixed v hv)

theorem Rejected.finish {tail : Wire}
    (h : Rejected l a x (BitVec.ofNat 64 (packetIndex x tail)) s)
    (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((failedRange a.b).map Observation.step) s t ∧
      Failed a x (.frameEncoding (x.wire.length - tail.length)) t := by
  obtain ⟨t,path,abi,status,out⟩ := returnMalformed e (h.active.result h.bank.saved) h.cursor c
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,path,abi,status,next,err,?_,?_⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (h.bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (h.bank.fixed v hv)

end Quic.FrameAck.RISCV64
