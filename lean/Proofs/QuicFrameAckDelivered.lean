import Proofs.QuicFrameAckBounds
import Reference.QuicOnAck

namespace Quic.FrameAck

def Range.receipt (r : Range) : OnAck.Range := ⟨r.smallest,r.largest⟩

def Request.ack (q : Request) : OnAck.Ack :=
  ⟨q.space,q.ranges.map Range.receipt,BitVec.ofNat 64 q.delay⟩

def ValidRange (nextPN : Nat) (r : Range) :=
  r.smallest ≤ r.largest ∧ r.largest < nextPN ∧ r.largest < 2^62

def Separated (r s : Range) := s.largest + 2 ≤ r.smallest

theorem Ordered.members {nextPN lo rs} (h : Ordered nextPN lo rs) :
    ∀ r ∈ rs, ValidRange nextPN r ∧ lo ≤ r.smallest := by
  induction h with
  | first bounds sent fits =>
    intro r hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨⟨bounds,sent,fits⟩,Nat.le_refl _⟩
  | more bounds gap earlier ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | tail
    · obtain ⟨lt,fit,_⟩ := earlier.top
      exact ⟨⟨bounds,by dsimp; omega,by dsimp; omega⟩,Nat.le_refl _⟩
    · exact ⟨(ih r tail).1,by have := (ih r tail).2; omega⟩

theorem Ordered.descending {nextPN lo rs} (h : Ordered nextPN lo rs) :
    rs.reverse.Pairwise Separated := by
  rw [List.pairwise_reverse]
  induction h with
  | first => simp
  | more bounds gap earlier ih =>
    rw [List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro r hr
    have := (earlier.members r hr).2
    change _ + 2 ≤ r.smallest
    dsimp
    omega

structure Delivered (size nextPN space used : Nat) (q : Request) : Prop where
  cursor : used ≤ size
  minimum : 2*q.ranges.length + 2 ≤ used
  nonempty : 0 < q.ranges.length
  capacity : q.ranges.length ≤ Expected.capacity
  spaceEq : q.space = space
  delay : q.delay < 2^64
  valid : ∀ r ∈ q.ranges, ValidRange nextPN r
  sorted : q.ranges.Pairwise Separated

def Bounded (size nextPN space : Nat) : Outcome → Prop
  | .truncated => True
  | .frameEncoding used | .protocolViolation used => used ≤ size
  | .ack used q => Delivered size nextPN space used q

theorem additional_bounded {size nextPN : Nat} {base : Request} {ecn : Bool}
    (delay : base.delay < 2^64) (count : Nat) {prior rs wire}
    (h : Prefix size nextPN prior rs wire) :
    Bounded size nextPN base.space (additional size base ecn count prior rs wire) := by
  induction count generalizing prior rs wire with
  | zero =>
    rw [additional]
    cases he : (if ecn then decodeECN wire else some wire) with
    | none => exact True.intro
    | some rest =>
      have fits : rest.length ≤ wire.length := by
        split at he
        · rw [ecn_triple] at he
          obtain ⟨⟨x,y,z,tail⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp he
          exact Nat.le_of_add_right_le (triple_fields eq).progress
        · cases he; exact Nat.le_refl _
      have len := h.used
      have pos := h.order.top.2.2
      refine ⟨Nat.sub_le _ _,?_,?_,?_,rfl,delay,?_,h.order.descending⟩
      · simp only [List.length_reverse]; omega
      · simpa using pos
      · simpa using Nat.le_of_lt h.room
      · intro r hr
        exact (h.order.members r (List.mem_reverse.mp hr)).1
  | succ count ih =>
    rw [additional]
    cases v : V2.reference wire with
    | error _ => exact True.intro
    | ok a =>
      obtain ⟨n,gap,len,rest⟩ := a
      dsimp only
      split
      · rename_i enough
        exact ih (h.extend (pair v) enough)
      · exact Nat.sub_le _ _

theorem reference_bounded {wire : Wire} (cap : wire.length ≤ 1504)
    (space : Nat) (ecn : Bool) (nextPN exponent : Nat) :
    Bounded wire.length nextPN space (reference wire space ecn nextPN exponent) := by
  unfold reference
  change Bounded _ _ _ (match triple wire with
    | none => .truncated
    | some (largest, delay, count, suffix) =>
      if nextPN ≤ largest then .protocolViolation (wire.length - suffix.length)
      else match decode suffix with
      | none => .truncated
      | some (first, rest) =>
        if first ≤ largest then
          additional wire.length ⟨space, delayMicros delay exponent, []⟩ ecn count
            (largest - first) [⟨largest - first, largest⟩] rest
        else .frameEncoding (wire.length - rest.length))
  cases ht : triple wire with
  | none => exact True.intro
  | some a =>
    obtain ⟨largest,delay,count,suffix⟩ := a
    dsimp only
    by_cases high : nextPN ≤ largest
    · rw [if_pos high]; exact Nat.sub_le _ _
    rw [if_neg high]
    cases hf : decode suffix with
    | none => exact True.intro
    | some b =>
      obtain ⟨first,rest⟩ := b
      dsimp only
      split
      · apply additional_bounded (base := ⟨space,delayMicros delay exponent,[]⟩) (ecn := ecn)
        · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide : wordMax < 2^64)
        refine ⟨cap,?_,.first (Nat.sub_le _ _) (by omega) (triple_fields ht).first⟩
        have := (triple_fields ht).progress
        have := (decode_field hf).positive
        simp only [List.length_cons,List.length_nil]
        omega
      · exact Nat.sub_le _ _

end Quic.FrameAck
