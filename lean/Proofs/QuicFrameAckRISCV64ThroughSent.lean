import Proofs.QuicFrameAckProtocolResult
import Proofs.QuicFrameAckRISCV64ReturnCases
import Proofs.QuicFrameAckSpaceChoice
import Proofs.QuicFrameAckRISCV64ThroughSpace
import Proofs.QuicFrameAckRISCV64Sent

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation}

def testedLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  selectedLog a x rest ++ (sentLog (selectSpace x.q) a.b).map Observation.step

theorem throughSent (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine)
    {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) :
    let next := x.first + (x.wire.length - suffix.length)
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a rest)) (testedLog a x rest) a.initial t ∧
      Active l a x.q t (if x.nextPN.toNat ≤ largest then 480 else 120) ∧
      HasWord t 18 (a.b.packet + BitVec.ofNat 64 next) ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t)
        (held a)
        [(88,BitVec.ofNat 64 next),(80,BitVec.ofNat 64 count),(72,BitVec.ofNat 64 delay),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      next ≤ a.b.stop ∧ bytesAt a.b (bytes a t) next = suffix ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  intro next
  obtain ⟨s,path,act,cur,last,bank,pn,bound,remaining,limit⟩ := throughSpace e d z valid rest full
  obtain ⟨t,check,after,same,pos,stop⟩ := sent e act bank (largest := BitVec.ofNat 64 largest)
    (by simp) pn cur last
  have small := (triple_fields full).first
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show largest < 2^64 by omega)] at after
  refine ⟨t,path.append (.block check (sentScope _ e)),after,pos,stop,?_,bound,?_,limit⟩
  · rw [same]
    exact bank.restrict (fun _ h => List.mem_cons_of_mem _ h)
  · rw [same];exact remaining

def unsentLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ (violationLog a.b ++ (positionLog a.b ++
    (resultLog a.b ++ restoreLog a.b))).map Observation.step

theorem unsent (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine)
    {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix))
    (high : x.nextPN.toNat ≤ largest) :
    x.result = .protocolViolation (x.wire.length - suffix.length) ∧
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a rest)) (unsentLog a x rest) a.initial t ∧
      restores a t ∧ HasWord t 10 0 ∧
      wordAt (bytes a t) a.b.result = cursor x.first x.result ∧
      wordAt (bytes a t) (a.b.result+8) = errorCode x.result ∧
      (∀ v : Address, a.b.state.Contains v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  have bad := protocolResult (x := x) full high
  obtain ⟨s,path,act,cur,_,bank,_,_,limit⟩ := throughSent e d z valid rest full
  rw [if_pos high] at act
  obtain ⟨t,tail,abi,status,out⟩ := returnViolation e (act.result bank.saved) cur
    (decoderChildren a (spaceChildren a rest))
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨bad,t,path.append tail,abi,status,?_,?_,?_,?_,limit⟩
  · rw [bad];exact next
  · rw [bad];exact err
  · exact fun v hv => (finishState e.geometry out v hv).trans (bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (bank.fixed v hv)

end Quic.FrameAck.RISCV64
