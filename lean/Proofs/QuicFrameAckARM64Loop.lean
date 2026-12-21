import Proofs.QuicFrameAckARM64Seed
import Proofs.QuicFrameAckAccumulator
import Proofs.QuicFrameAckARM64PairSites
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


def loopSlots (a : Invocation os) (_count _prior _index : Nat) : Slots :=
  held a

structure Loop (a : Invocation os) (x : Packet) (delay count prior : Nat)
    (rs : List Range) (wire : Wire) (s : Arm64.State) : Prop where
  live : Active a x.q s 320
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes s.mem)
    (loopSlots a count prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a.initial.mem) (pointer a.b x wire) (packetEnd a.b) wire
  cursor : reg s 20 = pointer a.b x wire
  stop : reg s 21 = packetEnd a.b
  num : reg s 24 = BitVec.ofNat 64 count
  low : reg s 25 = BitVec.ofNat 64 prior
  index : reg s 26 = BitVec.ofNat 64 rs.length
  bounded : count < 2^62
  ordered : Prefix x.wire.length x.nextPN.toNat prior rs wire

def loopStartLog (a : Invocation os) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children Arm64.State) :=
  limitedLog a x delay suffix rest ++ (seedLog os a.b).map Observation.step

theorem loopStart (e : Loaded l a) (d : DecoderLease a) (z : SpaceImage a) (v : SingleGrant a)
    {x : Packet} (valid : x.Valid a.b (bytes a.initial.mem)) (endOK : EndValid a.b)
    (rest : Children Arm64.State) {largest delay count first : Nat} {suffix tail : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix)) (sentPN : largest < x.nextPN.toNat)
    (one : Quic.FrameAck.decode suffix = some (first,tail)) (fit : first ≤ largest) :
    let lo := largest-first
    x.result = remaining x delay count lo [⟨lo,largest⟩] tail ∧
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
        (loopStartLog a x delay suffix rest) a.initial t ∧
      (decoderTrace a .header x.first x.wire).length ≤ 320 ∧
      (varintLog os.profile a.b suffix).length ≤ 67 ∧ Loop a x delay count lo [⟨lo,largest⟩] tail t := by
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

end Quic.FrameAck.ARM64
