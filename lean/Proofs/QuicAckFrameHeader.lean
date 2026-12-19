import Proofs.QuicAckFramePair
namespace Quic.AckFrame.Registered
open EthLib.Networking.Quic

variable {x : Input} {r : Interval} {rs : List Interval} {i : Nat}

def firstBytes (x : Input) := [2] ++ Varint.encodeList x.first.high
def delayBytes (x : Input) := firstBytes x ++ Varint.encodeList (delay x)
def amountBytes (h : Valid x) := delayBytes x ++ Varint.encodeList (countField h)
def headerBytes (h : Valid x) := amountBytes h ++ Varint.encodeList (span x.first)
def moreBytes (r : Interval) (rs : List Interval) := Frame.encodeRanges (additional r.low rs)

theorem payload_eq (h : Valid x) :
    payload h = headerBytes h ++ moreBytes x.first (selected x) := rfl

theorem more_cons (prev : Interval) :
    moreBytes prev (r :: rs) =
      Varint.encodeList (gap prev.low r) ++ Varint.encodeList (span r) ++ moreBytes r rs := by
  simp only [moreBytes,additional,Frame.encodeRanges,List.flatMap_cons]

theorem headerFits (h : Valid x) (ok : 40 ≤ room x) :
    x.start + (delayBytes x).length ≤ 1184 ∧ x.start + (amountBytes h).length ≤ 1184 ∧
    x.start + (headerBytes h).length ≤ 1184 := by
  have fit := (payload_fits h ok).2.2
  rw [payload_eq] at fit
  simp only [headerBytes,amountBytes,List.length_append] at fit ⊢
  omega

structure Remaining (x : Input) (i : Nat) (prev : Interval) (rs : List Interval) : Prop where
  here : Found x i prev
  tail : ∀ j r, rs[j]? = some r → Found x (i+1+j) r
  order : Descending prev.low rs
  bound : rs.length ≤ 11

theorem remainingStart (h : Valid x) : Remaining x 0 x.first (selected x) := by
  refine ⟨rfl,?_,descending_take h.order _,?_⟩
  · intro j r hj
    rw [Found,show 0+1+j = j+1 by omega,List.getElem?_cons_succ]
    change x.rest[j]? = some r
    rw [selected,List.getElem?_take] at hj
    split at hj
    · exact hj
    · contradiction
  · rw [selected_count]
    exact Nat.le_trans (Nat.min_le_right _ _) h.count

theorem Remaining.next {prev : Interval} (h : Remaining x i prev (r::rs)) :
    Remaining x (i+1) r rs := by
  refine ⟨h.tail 0 r rfl,?_,h.order.2.2,?_⟩
  · intro j v hj
    rw [show i+1+1+j = i+1+(j+1) by omega]
    exact h.tail (j+1) v hj
  · have := h.bound
    rw [List.length_cons] at this
    omega

end Quic.AckFrame.Registered
