import Proofs.QuicFrameAckARM64FirstParsed
import Proofs.QuicFrameAckARM64ThroughDelay
import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)


def throughFirstLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Arm64.State) :=
  scaledLog a x delay (singleChildren a rest) ++
    firstParsedLog a rest (a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-suffix.length))) suffix

theorem throughFirst (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a.initial.mem)) (endOK : EndValid a.b)
    (rest : Children Arm64.State) {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (throughFirstLog a x delay suffix rest) a.initial t ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (suffix.length ≠ 0 → (varintLog os.profile a.b suffix).length ≤ 67) ∧
      Working os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        (held a)
        [(88,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      match Quic.FrameAck.decode suffix with
      | none => Active a x.q t 616
      | some (first,tail) =>
          let ptr := a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-tail.length))
          Active a x.q t 292 ∧
          Segment a.b (bytes a.initial.mem) ptr (a.b.packet + BitVec.ofNat 64 a.b.stop) tail ∧
          reg t 0 = ptr ∧
          reg t 1 = BitVec.ofNat 64 first ∧
          reg t 21 = a.b.packet + BitVec.ofNat 64 a.b.stop ∧
          reg t 24 = BitVec.ofNat 64 count := by
  obtain ⟨s,run,ready,cur,last,num,bank,bound,data,limit⟩ :=
    throughDelay e d z valid (singleChildren a rest) full sentPN
  have g := e.geometry
  rw [bytesAt_equal (m := bytes s.mem) (t := bytes a.initial.mem) g
    (fun v hv => bank.fixed v (g.protectedRead (by simp) hv))] at data
  have seg := segment g endOK bound data
  have spare : ∀ j ∈ (held a).map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96 := by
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
    exact ⟨done,region,ptr,val,stop.trans last,counter.trans num⟩

theorem shortFirst (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a.initial.mem)) (endOK : EndValid a.b)
    (rest : Children Arm64.State) {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat)
    (short : Quic.FrameAck.decode suffix = none) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (throughFirstLog a x delay suffix rest ++ (truncLog a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step) a.initial t ∧
      restores a t ∧ reg t 0 = 0 ∧
      wordAt (bytes t.mem) a.b.result = 0 ∧ wordAt (bytes t.mem) (a.b.result+8) = 7 ∧
      (∀ v : Address, a.b.state.Contains v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (suffix.length ≠ 0 → (varintLog os.profile a.b suffix).length ≤ 67) := by
  obtain ⟨s,run,limit,small,work,outcome⟩ := throughFirst e d z v valid endOK rest full sentPN
  rw [short] at outcome
  have act : Active a x.q s 616 := outcome
  obtain ⟨t,path,abi,status,out⟩ := truncated e (act.result work.saved) (decoderChildren a (spaceChildren a (singleChildren a rest)))
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,run.append path,abi,status,next,err,?_,?_,limit,small⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (work.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (work.fixed v hv)

end Quic.FrameAck.ARM64
