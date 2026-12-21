import Proofs.QuicFrameAckRISCV64ThroughGap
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

def widthLog (b : Buffers) (i prior gap len : Nat) : List Event :=
  if prior < gap+2 then [] else widthGuardLog b ++
    if gap+2+len ≤ prior then rowBackLog b i else []

theorem throughWidth (e : Loaded l a) {x : Packet} {delay count prior gap len n : Nat}
    {rs : List Range} {wire tail : Wire} {s u : RAMMachine}
    (gate : Gate l a x delay (count+1) prior rs wire s)
    (h : GapState l a x delay count prior gap len rs tail u)
    (field : Pair wire tail n gap len) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((widthLog a.b rs.length prior gap len).map Observation.step) u t ∧
      (if gap+2+len ≤ prior then Loop l a x delay count (prior-(gap+2)-len)
        (⟨prior-(gap+2)-len,prior-(gap+2)⟩::rs) tail t
      else Rejected l a x (BitVec.ofNat 64 (packetIndex x tail)) t) := by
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
      (curr _ h.cursor) (stop _ h.stop) high width
      (num _ h.num) (pos _ h.index) c
    simp only [if_pos enough,List.map_append]
    exact ⟨t,(Route.block path (widthGuardScope e)).append back,res⟩
  · rw [if_pos (by omega)] at done
    simp only [if_neg enough,List.append_nil]
    exact ⟨v,.block path (widthGuardScope e),done,
      loopKeep (count := count+1) (prior := prior) (index := rs.length) bank,(curr _ h.cursor)⟩

end Quic.FrameAck.RISCV64
