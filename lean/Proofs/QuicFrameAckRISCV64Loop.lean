import Proofs.QuicFrameAckRISCV64Seed
import Proofs.QuicFrameAckAccumulator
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


def loopSlots (a : Invocation) (_count _prior _index : Nat) : Slots :=
  held a

structure Loop (l : Load .linuxRV) (a : Invocation) (x : Packet) (delay count prior : Nat)
    (rs : List Range) (wire : Wire) (s : RAMMachine) : Prop where
  live : Active l a x.q s 262
  bank : Working .linuxRV a.b (bytes a a.initial) (bytes a s)
    (loopSlots a count prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a a.initial) (pointer a.b x wire) (packetEnd a.b) wire
  cursor : HasWord s 18 (pointer a.b x wire)
  stop : HasWord s 19 (packetEnd a.b)
  num : HasWord s 22 (BitVec.ofNat 64 count)
  low : HasWord s 23 (BitVec.ofNat 64 prior)
  index : HasWord s 24 (BitVec.ofNat 64 rs.length)
  bounded : count < 2^62
  ordered : Prefix x.wire.length x.nextPN.toNat prior rs wire

def loopStartLog (a : Invocation) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children RAMMachine) :=
  limitedLog a x delay suffix rest ++ (seedLog a.b).map Observation.step

theorem loopStart (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a a.initial)) (endOK : EndValid a.b)
    (rest : Children RAMMachine) {largest delay count first : Nat} {suffix tail : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat)
    (one : Quic.FrameAck.decode suffix = some (first,tail)) (fit : first ≤ largest) :
    let lo := largest-first
    x.result = remaining x delay count lo [⟨lo,largest⟩] tail ∧
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (loopStartLog a x delay suffix rest) a.initial t ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (varintLog a.b suffix).length ≤ 67 ∧ Loop l a x delay count lo [⟨lo,largest⟩] tail t := by
  intro lo
  obtain ⟨s,path,lim,small,bank,act,seg,cur,last,num,top,val⟩ :=
    throughLimit e d z v valid endOK rest full sentPN one
  rw [if_neg (Nat.not_lt_of_ge fit)] at act
  obtain ⟨t,write,done,stored,ptr,stop,number,prior,index⟩ :=
    seed e act bank (by intro j hj;simp at hj;omega) cur last num top val
  rw [subNat fit] at stored prior
  have cap : x.wire.length ≤ 1504 := by rw [valid.length e.geometry];exact valid.size
  refine ⟨?_,t,path.append (.block write (seedScope e)),lim,small,done,
    firstBank (x := x) (delay := delay) (largest := largest) (first := first) stored,
    seg,ptr,stop,number,prior,index,(triple_fields full).third,startPrefix cap full sentPN one fit⟩
  rw [afterTriple full sentPN,one]
  simp only [if_pos fit]
  all_goals rfl

end Quic.FrameAck.RISCV64
