import Proofs.QuicFrameAckRISCV64RowNext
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

def rowBackLog (b : Buffers) (i : Nat) :=
  rowCheckLog b ++ (rowLocateLog b ++ (rowStoreLog b i ++ rowNextLog b))

theorem rowBack (e : Loaded l a) {u0 : RAMMachine} {x : Packet} {wire tail : Wire}
    {delay count prior n gap len : Nat} {rs : List Range}
    (act : Active l a x.q u0 366)
    (bank : Working .linuxRV a.b (bytes a a.initial) (bytes a u0) (loopSlots a (count+1) prior rs.length)
      (rows rs ++ retained x delay))
    (seg : Segment a.b (bytes a a.initial) (pointer a.b x tail) (packetEnd a.b) tail)
    (ord : Prefix x.wire.length x.nextPN.toNat prior rs wire)
    (pair : Pair wire tail n gap len) (enough : gap + 2 + len ≤ prior) (bound : count+1 < 2^62)
    (cursor : HasWord u0 18 (pointer a.b x tail)) (stop : HasWord u0 19 (packetEnd a.b))
    (top : HasWord u0 28 (BitVec.ofNat 64 (prior-(gap+2)))) (width : HasWord u0 6 (BitVec.ofNat 64 len))
    (num : HasWord u0 22 (BitVec.ofNat 64 (count+1))) (pos : HasWord u0 24 (BitVec.ofNat 64 rs.length))
    (c : Children RAMMachine) :
    let hi := prior-(gap+2)
    let lo := hi-len
    ∃ t, Route engine .linuxRV a.b c ((rowBackLog a.b rs.length).map Observation.step) u0 t ∧
      Loop l a x delay count lo (⟨lo,hi⟩::rs) tail t := by
  intro hi lo
  have room := ord.room
  obtain ⟨u,check,a1,b1,sub,high,index,p0,p1,p2⟩ :=
    rowCheck e (count := count+1) (prior := prior) (index := rs.length)
      act bank room top width pos
  rw [subNat (show len ≤ prior-(gap+2) by omega)] at sub
  obtain ⟨v,locate,a2,mem,loc,q0,q1,q2,q3,q4,q5⟩ :=
    rowLocate e (index := rs.length) a1 index
  obtain ⟨w,store,a3,b3,r0,r1,r2,r3,r4⟩ :=
    rowStore e (v := ⟨lo,hi⟩) (rs := rs) (ys := retained x delay)
      a2 (mem.symm ▸ b1) room (retainedBound x delay) loc (q3 _ sub) (q5 _ high)
  obtain ⟨t,back,a4,b4,cursor',stop',count',low',idx'⟩ :=
    rowNext e (count := count) (index := rs.length) (lo := lo) a3 b3
      (r0 _ (q0 _ (p0 _ cursor))) (r1 _ (q1 _ (p1 _ stop)))
      (r2 _ (q2 _ (p2 _ num))) (r3 _ (q3 _ sub)) (r4 _ (q4 _ index))
  refine ⟨t,.block (check.append (locate.append (store.append back))) ?_,
    a4,b4,seg,cursor',stop',count',low',idx',by omega,ord.extend pair enough⟩
  exact (rowCheckScope e).append ((rowLocateScope e).append ((rowStoreScope e room).append (rowNextScope e)))

end Quic.FrameAck.RISCV64
