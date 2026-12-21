import Expected.QuicConnTellData
import Proofs.QuicStreamCreditReference
import Proofs.QuicConnTell

namespace Quic.ConnTell.Registered
namespace Budget

open Quic.StreamTell
open Quic.StreamCredit (maxOffset maxOffset_value)
set_option maxHeartbeats 4000000

def peers (f : ConnTell.Word) := if f &&& 1 = 0 then 1 else 0

structure Holds (s : State) (bytes done : Nat) : Prop where
  accounted : s.credit.connection.consumed.toNat + bytes ≤ s.credit.connection.advertised.toNat
  bounded : s.credit.connection.advertised.toNat ≤ maxOffset
  slots : s.peerDone + done ≤ 2^60

variable {s : State} {n d : Nat} (q : StreamTell.Request)

private theorem bit (f : ConnTell.Word) :
    peers (f ||| 8448) = peers f ∧ peers ((f &&& ~~~8) ||| 16384) = peers f ∧
    peers (f &&& ~~~2) = peers f ∧ peers (f ||| 4096) = peers f := by
  have h (x y : ConnTell.Word) (eq : x &&& 1 = y &&& 1) : peers x = peers y := by unfold peers;rw [eq]
  refine ⟨h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_⟩
  all_goals simp only [BitVec.and_or_distrib_right,BitVec.and_assoc,
    show (~~~(8 : ConnTell.Word)) &&& 1 = 1 from rfl,
    show (~~~(2 : ConnTell.Word)) &&& 1 = 1 from rfl,
    show (8448 : ConnTell.Word) &&& 1 = 0 from rfl,
    show (16384 : ConnTell.Word) &&& 1 = 0 from rfl,
    show (4096 : ConnTell.Word) &&& 1 = 0 from rfl]
  all_goals simp

theorem finishOK (h : Holds s n (peers (flags s) + d)) : Holds (finish q s) n d := by
  let t := {s with credit := StreamCredit.reference q.windows s.credit}
  have same : peers (flags t) = peers (flags s) := by
    simp only [t,flags,StreamCredit.reference,StreamCredit.replenish,StreamCredit.maxStreamData]
    split
    · split
      · exact (bit _).2.2.2
      · rfl
    · rfl
  have cr := StreamCredit.replenish_contract q.windows.connection StreamCredit.maxData
    s.credit.connection ⟨Nat.le_trans (Nat.le_add_right _ _) h.accounted,h.bounded⟩
  have ok : Holds t n (peers (flags t) + d) := by
    rw [same]
    refine ⟨?_,cr.2.1.2,h.slots⟩
    change (StreamCredit.replenish _ _ _).consumed.toNat + n ≤ _
    rw [cr.1]
    exact Nat.le_trans h.accounted cr.2.2.1
  have base : Holds t n d := ⟨ok.accounted,ok.bounded,by have := ok.slots;omega⟩
  change Holds (if complete (flags t) then
    {(if flags t &&& 1 = 0 then replenish q t else t) with freed := true} else t) n d
  split
  · by_cases inc : flags t &&& 1 = 0
    · have step := ok.slots
      rw [peers,if_pos inc] at step
      rw [if_pos inc]
      unfold replenish
      dsimp only
      split <;> exact ⟨ok.accounted,ok.bounded,show t.peerDone + 1 + d ≤ 2^60 by omega⟩
    · rw [if_neg inc]
      exact ⟨base.accounted,base.bounded,base.slots⟩
  · exact base

theorem ackOK (h : Holds s n (peers (flags s) + d)) : Holds (acknowledge q s) n d := by
  unfold acknowledge
  split
  · exact finishOK q h
  split
  · exact ⟨h.accounted,h.bounded,by have := h.slots;omega⟩
  · exact finishOK q ⟨h.accounted,h.bounded,h.slots⟩

theorem resetOK (h : Holds s n (peers (flags s) + d)) : Holds (reset q s) n d := by
  unfold reset
  split
  · exact ackOK q h
  split
  · exact ⟨h.accounted,h.bounded,by have := h.slots;omega⟩
  · refine ackOK q ⟨h.accounted,h.bounded,?_⟩
    change s.peerDone + (peers ((flags s &&& ~~~8) ||| 16384) + d) ≤ _
    rw [(bit _).2.1]
    exact h.slots

theorem finalOK (h : Holds s n (peers (flags s) + d)) : Holds (finalSize q s) n d := by
  unfold finalSize
  split
  · exact resetOK q h
  split
  · exact ⟨h.accounted,h.bounded,by have := h.slots;omega⟩
  · refine resetOK q ⟨h.accounted,h.bounded,?_⟩
    change s.peerDone + (peers (flags s ||| 8448) + d) ≤ _
    rw [(bit _).1]
    exact h.slots

theorem receiveOK (xs : List Segment)
    (h : Holds s ((xs.flatMap Segment.data).length + n) (peers (flags s) + d)) :
    Holds (receive q s xs) n d := by
  induction xs generalizing s with
  | nil =>
    rw [receive]
    exact finalOK q (by simpa using h)
  | cons x xs ih =>
    have haveBytes := h.accounted
    simp only [List.flatMap_cons,List.length_append] at haveBytes
    have left : Holds s n (peers (flags s) + d) := ⟨by omega,h.bounded,h.slots⟩
    rw [receive]
    split
    · exact finalOK q left
    split
    · exact ⟨left.accounted,h.bounded,by have := h.slots;omega⟩
    let k := min x.data.length (StreamTell.room q s / 8 * 8 - 32)
    have cap := h.bounded
    rw [maxOffset_value] at cap
    have small : k ≤ x.data.length := Nat.min_le_left _ _
    have taken : (s.credit.connection.consumed + BitVec.ofNat 64 k).toNat +
        ((xs.flatMap Segment.data).length + n) ≤ s.credit.connection.advertised.toNat := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    dsimp only
    split
    · exact ⟨Nat.le_trans (Nat.add_le_add_left (by omega) _) taken,h.bounded,
        show s.peerDone + d ≤ 2^60 by have := h.slots;omega⟩
    · exact ih ⟨taken,h.bounded,h.slots⟩

theorem referenceOK
    (h : Holds s ((s.queue.flatMap Segment.data).length + n) (peers (flags s) + d)) :
    Holds (StreamTell.reference q s) n d := by
  have base : Holds s n d := ⟨by have := h.accounted;omega,h.bounded,by have := h.slots;omega⟩
  unfold StreamTell.reference
  split
  · exact receiveOK q _ h
  split
  · exact base
  split
  · exact base
  refine receiveOK q _ ⟨h.accounted,h.bounded,?_⟩
  change s.peerDone + (peers (flags s &&& ~~~2) + d) ≤ _
  rw [(bit _).2.2.1]
  exact h.slots

end Budget
end Quic.ConnTell.Registered
