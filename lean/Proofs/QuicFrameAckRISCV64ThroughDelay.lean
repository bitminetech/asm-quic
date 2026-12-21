import Proofs.QuicFrameAckRISCV64WriteDelay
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

def scaledLog (a : Invocation) (x : Packet) (delay : Nat) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  testedLog a x rest ++ ((readDelayLog a.b).map Observation.step ++
    ((arithmeticLog a.b (BitVec.ofNat 64 delay) x.exponent).map Observation.step ++
      (writeDelayLog a.b).map Observation.step))

theorem throughDelay (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine)
    {largest delay count : Nat} {suffix : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix))
    (sentPN : largest < x.nextPN.toNat) :
    let next := x.first + (x.wire.length - suffix.length)
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a rest)) (scaledLog a x delay rest) a.initial t ∧
      Active l a x.q t 154 ∧
      HasWord t 18 (a.b.packet + BitVec.ofNat 64 next) ∧
      HasWord t 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) ∧
      HasWord t 22 (BitVec.ofNat 64 count) ∧
      Working .linuxRV a.b (bytes a a.initial) (bytes a t)
        (held a)
        [(88,BitVec.ofNat 64 (delayMicros delay x.exponent.toNat)),
         (64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] ∧
      next ≤ a.b.stop ∧ bytesAt a.b (bytes a t) next = suffix ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 := by
  intro next
  obtain ⟨s,path,act,cur,last,bank,bound,_,limit⟩ := throughSent e d z valid rest full
  rw [if_neg (Nat.not_le_of_gt sentPN)] at act
  obtain ⟨u,read,ready,work,pos,stop,num,raw,ex⟩ := readDelay e valid act bank cur last
  obtain ⟨v,compute,after,same,ptr,endPtr,n,value⟩ :=
    arithmetic e ready valid.negotiated raw ex pos stop num
  have small := (triple_fields full).second
  rw [scaled,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show delay < 2^64 by omega)] at value
  have before : Working .linuxRV a.b (bytes a a.initial) (bytes a v)
      (held a)
      [(64,BitVec.ofNat 64 largest),(104,0),(96,x.q.kind)] := by
    rw [same]
    exact work.restrictWork (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  obtain ⟨t,write,done,result,current,endPos,countReg⟩ :=
    writeDelay e after before ptr endPtr n value
  refine ⟨t,path.append ((Route.block read (readDelayScope e)).append
    ((Route.block compute (arithmeticScope e _ _)).append (.block write (writeDelayScope e)))),
    done,current,endPos,countReg,result,bound,?_,limit⟩
  have eq := bytesAt_equal (m := bytes a t) (t := bytes a a.initial) e.geometry
    (fun v hv => result.fixed v (e.geometry.protectedRead (by simp) hv)) next
  rw [eq]
  unfold next
  rw [← bytesAt_suffix e.geometry,valid.bytes]
  exact (triple_fields full).suffix.symm

end Quic.FrameAck.RISCV64
