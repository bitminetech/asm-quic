import Proofs.QuicFrameAckRISCV64FirstParsed
import Proofs.QuicFrameAckRISCV64ThroughDelay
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


def throughFirstLog (a : Invocation) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children RAMMachine) :=
  scaledLog a x delay (singleChildren a rest) ++
    firstParsedLog a rest (a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-suffix.length))) suffix

theorem throughFirst (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a a.initial)) (endOK : EndValid a.b)
    (rest : Children RAMMachine) {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (throughFirstLog a x delay suffix rest) a.initial t ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (suffix.length ≠ 0 → (varintLog a.b suffix).length ≤ 67) ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t)
        (held a)
        [(88,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      match Quic.FrameAck.decode suffix with
      | none => Active l a x.q t 490
      | some (first,tail) =>
          let ptr := a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-tail.length))
          Active l a x.q t 238 ∧
          Segment a.b (bytes a a.initial) ptr (a.b.packet + BitVec.ofNat 64 a.b.stop) tail ∧
          HasWord t 10 (ptr) ∧
          HasWord t 11 (BitVec.ofNat 64 first) ∧
          HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
          HasWord t 22 (BitVec.ofNat 64 count) := by
  obtain ⟨s,run,ready,cur,last,num,bank,bound,data,limit⟩ :=
    throughDelay e d z valid (singleChildren a rest) full sentPN
  have g := e.geometry
  rw [bytesAt_equal (m := bytes a s) (t := bytes a a.initial) g
    (fun v hv => bank.fixed v (g.protectedRead (by simp) hv))] at data
  have seg := segment g endOK bound data
  have spare : ∀ j ∈ (held a).map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112 := by
    intro j hj
    simp [held,saved] at hj
    omega
  obtain ⟨t,path,small,words,outcome⟩ := firstParsed e v rest seg ready bank spare cur last
  refine ⟨t,run.append path,limit,small,words,?_⟩
  cases ok : Quic.FrameAck.decode suffix with
  | none => rw [ok] at outcome;exact outcome
  | some pair =>
    obtain ⟨first,tail⟩ := pair
    rw [ok] at outcome
    obtain ⟨done,region,ptr,val,_,stop,counter⟩ := outcome
    have hi := (triple_fields full).progress
    have len := (decode_field ok).size
    have addr : a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-suffix.length)) +
        BitVec.ofNat 64 (suffix.length-tail.length) = a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-tail.length)) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      congr 2
      omega
    unfold Vget.relativeAddress at region ptr
    rw [addr] at region ptr
    exact ⟨done,region,ptr,val,stop _ last,counter _ num⟩

theorem shortFirst (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a a.initial)) (endOK : EndValid a.b)
    (rest : Children RAMMachine) {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat)
    (short : Quic.FrameAck.decode suffix = none) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (throughFirstLog a x delay suffix rest ++ (truncLog a.b ++ (resultLog a.b ++ restoreLog a.b)).map Observation.step) a.initial t ∧
      restores a t ∧ HasWord t 10 (0) ∧
      wordAt (bytes a t) a.b.result = 0 ∧ wordAt (bytes a t) (a.b.result+8) = 7 ∧
      (∀ v : Address, a.b.state.Contains v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (suffix.length ≠ 0 → (varintLog a.b suffix).length ≤ 67) := by
  obtain ⟨s,run,limit,small,work,outcome⟩ := throughFirst e d z v valid endOK rest full sentPN
  rw [short] at outcome
  have act : Active l a x.q s 490 := outcome
  obtain ⟨t,path,abi,status,out⟩ := truncated e (act.result work.saved) (decoderChildren a (spaceChildren a (singleChildren a rest)))
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,run.append path,abi,status,next,err,?_,?_,limit,small⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (work.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (work.fixed v hv)

end Quic.FrameAck.RISCV64
