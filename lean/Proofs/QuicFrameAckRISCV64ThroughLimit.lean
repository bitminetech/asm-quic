import Proofs.QuicFrameAckRISCV64FirstLimit
import Proofs.QuicFrameAckFirstResult
import Proofs.QuicFrameAckRISCV64FirstSites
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


def limitedLog (a : Invocation) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children RAMMachine) :=
  throughFirstLog a x delay suffix rest ++ (firstLimitLog a.b).map Observation.step

theorem throughLimit (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a a.initial)) (endOK : EndValid a.b)
    (rest : Children RAMMachine) {largest delay count first : Nat} {suffix tail : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat)
    (one : Quic.FrameAck.decode suffix = some (first,tail)) :
    let next := BitVec.ofNat 64 (x.first + (x.wire.length-tail.length))
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (limitedLog a x delay suffix rest) a.initial t ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (varintLog a.b suffix).length ≤ 67 ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t)
        (held a)
        [(88,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      Active l a x.q t (if largest < first then 476 else 248) ∧
      Segment a.b (bytes a a.initial) (a.b.packet+next) (a.b.packet + BitVec.ofNat 64 a.b.stop) tail ∧
      HasWord t 18 (a.b.packet+next) ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      HasWord t 22 (BitVec.ofNat 64 count) ∧
      HasWord t 5 (BitVec.ofNat 64 largest) ∧
      HasWord t 11 (BitVec.ofNat 64 first) := by
  intro next
  obtain ⟨s,path,lim,small,bank,outcome⟩ := throughFirst e d z v valid endOK rest full sentPN
  rw [one] at outcome
  obtain ⟨act,seg,cur,val,stop,num⟩ := outcome
  obtain ⟨t,check,done,same,ptr,last,counter,hi,lo⟩ :=
    firstLimit e act (bank.work.value 64 (BitVec.ofNat 64 largest) (by simp)) cur val stop num
  have := (triple_fields full).first
  have := (decode_field one).fits
  have := (decode_field one).positive
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show largest < 2^64 by omega),
    Nat.mod_eq_of_lt (show first < 2^64 by omega)] at done
  exact ⟨t,path.append (.block check (firstLimitScope e)),lim,small (by omega),
    by rw [same];exact bank,done,seg,ptr,last,counter,hi,lo⟩

theorem malformedFirst (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a a.initial)) (endOK : EndValid a.b)
    (rest : Children RAMMachine) {largest delay count first : Nat} {suffix tail : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat)
    (one : Quic.FrameAck.decode suffix = some (first,tail)) (tooLong : largest < first) :
    x.result = .frameEncoding (x.wire.length - tail.length) ∧
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (limitedLog a x delay suffix rest ++ (malformedLog a.b ++ (positionLog a.b ++ (resultLog a.b ++ restoreLog a.b))).map Observation.step) a.initial t ∧
      restores a t ∧ HasWord t 10 (0) ∧
      wordAt (bytes a t) a.b.result = cursor x.first x.result ∧
      wordAt (bytes a t) (a.b.result+8) = errorCode x.result ∧
      (∀ v : Address, a.b.state.Contains v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (varintLog a.b suffix).length ≤ 67 := by
  have err := firstTooLong (x := x) full sentPN one tooLong
  obtain ⟨s,run,limit,small,bank,act,_,cur,_⟩ := throughLimit e d z v valid endOK rest full sentPN one
  rw [if_pos tooLong] at act
  obtain ⟨t,path,abi,status,out⟩ := returnMalformed e (act.result bank.saved) cur (decoderChildren a (spaceChildren a (singleChildren a rest)))
  obtain ⟨next,code⟩ := finishResult e.geometry out
  refine ⟨err,t,run.append path,abi,status,?_,?_,?_,?_,limit,small⟩
  · rw [err];exact next
  · rw [err];exact code
  · exact fun v hv => (finishState e.geometry out v hv).trans (bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (bank.fixed v hv)

end Quic.FrameAck.RISCV64
