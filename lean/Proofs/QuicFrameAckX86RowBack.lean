import Proofs.QuicFrameAckX86RowNext
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def rowBackLog (os : OS) (b : Buffers) (i : Nat) :=
  rowCheckLog os b ++ (rowLocateLog os b ++ (rowStoreLog os b i ++ rowNextLog os b))

theorem rowBack (e : Loaded l a) {u0 : Cpu} {x : Packet} {wire tail : Wire}
    {delay count prior n gap len : Nat} {rs : List Range}
    (act : Active a x.q u0 552)
    (bank : Working os.profile a.b (bytes a.initial.mem) (bytes u0.mem) (loopSlots a (count+1) prior rs.length)
      (rows rs ++ retained x delay))
    (seg : Segment a.b (bytes a.initial.mem) (pointer a.b x tail) (packetEnd a.b) tail)
    (ord : Prefix x.wire.length x.nextPN.toNat prior rs wire)
    (pair : Pair wire tail n gap len) (enough : gap + 2 + len ≤ prior) (bound : count+1 < 2^62)
    (cursor : u0.regs.rbp = pointer a.b x tail) (stop : u0.regs.r12 = packetEnd a.b)
    (top : u0.regs.r8 = BitVec.ofNat 64 (prior-(gap+2))) (width : u0.regs.rdx = BitVec.ofNat 64 len)
    (c : Children Cpu) :
    let hi := prior-(gap+2)
    let lo := hi-len
    ∃ t, Route engine os.profile a.b c ((rowBackLog os a.b rs.length).map Observation.step) u0 t ∧
      Loop a x delay count lo (⟨lo,hi⟩::rs) tail t := by
  intro hi lo
  have room := ord.room
  obtain ⟨u,check,a1,b1,sub,high,index,p0,p1⟩ :=
    rowCheck e (count := count+1) (prior := prior) (index := rs.length)
      act bank room top width
  rw [subNat (show len ≤ prior-(gap+2) by omega)] at b1 sub
  obtain ⟨v,locate,a2,mem,loc,q0,q1,q3,q5⟩ :=
    rowLocate e (index := rs.length) a1 (b1.bank.value 0 _ (by simp [held])) index
  obtain ⟨w,store,a3,b3,r0,r1⟩ :=
    rowStore e (v := ⟨lo,hi⟩) (rs := rs) (ys := retained x delay)
      a2 (mem.symm ▸ b1) room (retainedBound x delay) loc (q3.trans sub) (q5.trans high)
  obtain ⟨t,back,a4,b4,cursor',stop'⟩ :=
    rowNext e (count := count) (index := rs.length) (lo := lo) a3 b3
      (r0.trans (q0.trans (p0.trans cursor))) (r1.trans (q1.trans (p1.trans stop)))
  refine ⟨t,.block (check.append (locate.append (store.append back))) ?_,
    a4,b4,seg,cursor',stop',by omega,ord.extend pair enough⟩
  exact (rowCheckScope e).append ((rowLocateScope e).append ((rowStoreScope e room).append (rowNextScope e)))

end Quic.FrameAck.X86_64
