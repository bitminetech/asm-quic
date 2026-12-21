import Proofs.QuicFrameAckARM64ThroughGap
import Proofs.QuicFrameAckRestore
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

def widthLog (os : OS) (b : Buffers) (i prior gap len : Nat) : List Event :=
  if prior < gap+2 then [] else widthGuardLog os b ++
    if gap+2+len ≤ prior then rowBackLog os b i else []

theorem throughWidth (e : Loaded l a) {x : Packet} {delay count prior gap len n : Nat}
    {rs : List Range} {wire tail : Wire} {s u : Arm64.State}
    (gate : Gate a x delay (count+1) prior rs wire s)
    (h : GapState a x delay count prior gap len rs tail u)
    (field : Pair wire tail n gap len) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((widthLog os a.b rs.length prior gap len).map Observation.step) u t ∧
      (if gap+2+len ≤ prior then Loop a x delay count (prior-(gap+2)-len)
        (⟨prior-(gap+2)-len,prior-(gap+2)⟩::rs) tail t
      else Rejected a x (BitVec.ofNat 64 (packetIndex x tail)) t) := by
  have act := h.live
  unfold widthLog
  by_cases fail : prior < gap+2
  · rw [if_pos fail] at act ⊢
    simp only [if_neg (show ¬ gap+2+len ≤ prior by omega)]
    exact ⟨u,.block (.nil u) Scoped.empty,act,
      loopKeep (count := count+1) (prior := prior) (index := rs.length) h.bank,h.cursor⟩
  rw [if_neg fail] at act ⊢
  obtain ⟨v,path,done,same,high,width,curr,stop,num,pos⟩ :=
    widthGuard e act h.low h.need h.width
  rw [subNat (Nat.le_of_not_gt fail)] at done high
  have small := gate.ordered.order.top.2.1
  have bound := field.lenFits
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : prior-(gap+2)<2^64),
    Nat.mod_eq_of_lt (by omega : len<2^64)] at done
  have bank := same.symm ▸ h.bank
  by_cases enough : gap+2+len ≤ prior
  · rw [if_neg (by omega)] at done
    obtain ⟨t,back,res⟩ := rowBack e (count := count) (delay := delay)
      done bank h.segment gate.ordered field enough gate.bounded
      (curr.trans h.cursor) (stop.trans h.stop) high width
      (num.trans h.num) (pos.trans h.index) c
    simp only [if_pos enough,List.map_append]
    exact ⟨t,(Route.block path (widthGuardScope e)).append back,res⟩
  · rw [if_pos (by omega)] at done
    simp only [if_neg enough,List.append_nil]
    exact ⟨v,.block path (widthGuardScope e),done,
      loopKeep (count := count+1) (prior := prior) (index := rs.length) bank,(curr.trans h.cursor)⟩

end Quic.FrameAck.ARM64
