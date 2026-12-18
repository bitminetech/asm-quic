import Proofs.QuicOnResetStreamLimitScopes
import Proofs.QuicRxLimitsArithmetic
import Proofs.QuicDropSpaceRecordsWords

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.PeerStream.Registered (Agree)
open Quic.RxLimits (address advances wordOutcome wordOutcome_eq_reference)

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v : Address}

theorem sameWrite (m : Bytes) (v : Address) :
    written m v (wordAt m v) = m := by
  have bound : readLE m v.toNat 8 < 2^64 := DropSpaceRecords.readBound m v.toNat
  refine Eq.trans ?_ (DropSpaceRecords.writeRead m v.toNat)
  funext i
  unfold written wordAt Write.apply DropSpaceRecords.writeWord
  dsimp only
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  split
  · rename_i h
    simp [Vector.getD,show i - v.toNat < 8 by omega]
    rfl
  · rfl

theorem unchangedTotals (s : RxLimits.ReceiveState) (r : RxLimits.Request) (h : ¬ advances s r) :
    (RxLimits.reference s r).state.streamSeen = s.streamSeen ∧
    (RxLimits.reference s r).state.connectionSeen = s.connectionSeen := by
  rw [← wordOutcome_eq_reference]
  unfold wordOutcome
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  · simp [h]

def limitBytes (q : RxLimits.Public) (mem : Bytes) :=
  let out := wordOutcome q.state q.request
  let grown :=
    if out.decision = .accepted ∧ advances q.state q.request then
      written (written mem (address q.buffers.stream 320) out.state.streamSeen)
        (address q.buffers.connection 2136) out.state.connectionSeen
    else mem
  let finished :=
    if out.decision = .accepted ∧ q.request.declaresFinal ≠ 0 then
      written grown (address q.buffers.stream 328) out.state.streamFinal
    else grown
  written finished q.buffers.output out.decision.transportError

variable (r : Resources b m)

def creditResult := limits (resolved r) (conn r) r.size

def creditStores (mem : Bytes) :=
  let out := creditResult r
  let z := written mem (address (pointer r) 320) out.state.streamSeen
  let y := written z (address (connection r) 2136) out.state.connectionSeen
  written y (address (pointer r) 328) out.state.streamFinal

theorem limitBytes_eq (g : Geometry p b) (nz : (resolved r).offset ≠ 0)
    (same : Agree b.extent (view mem b.state) (resolved r).arena) :
    limitBytes (limitKey r p) mem =
      written (if (creditResult r).decision = .accepted then creditStores r mem else mem)
        b.output (creditResult r).decision.transportError := by
  have out : wordOutcome (limitKey r p).state (limitKey r p).request = creditResult r :=
    wordOutcome_eq_reference _ _
  have fin : (limitKey r p).request.declaresFinal ≠ 0 := by change (1 : BitVec 64) ≠ 0; decide
  simp only [limitBytes,out,fin,and_true]
  by_cases ok : (creditResult r).decision = .accepted
  · by_cases grow : advances (limitKey r p).state (limitKey r p).request
    · simp only [ok,grow,and_self,if_true]; rfl
    have unchanged := unchangedTotals (credit (resolved r).arena (conn r) (resolved r).offset) (declaration r.size) grow
    have st := creditState r g nz same
    have first := congrArg RxLimits.ReceiveState.streamSeen st
    have second := congrArg RxLimits.ReceiveState.connectionSeen st
    simp only [RxLimits.readState,limitBuffers,RxLimits.streamSeenOffset,
      RxLimits.connectionSeenOffset] at first second
    have f : (creditResult r).state.streamSeen = wordAt mem (address (pointer r) 320) := by
      rw [first]; exact unchanged.1
    have c : (creditResult r).state.connectionSeen = wordAt mem (address (connection r) 2136) := by
      rw [second]; exact unchanged.2
    simp only [ok,grow,and_false,if_false,if_true,creditStores,f,c,sameWrite]
    rfl
  · simp only [ok,false_and,if_false]; rfl

end Quic.OnResetStream.Registered
