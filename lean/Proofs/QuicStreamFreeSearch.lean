import Proofs.QuicStreamFreePlan

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

theorem front_append (xs ys : List Nat) (j : Nat) :
    front (xs ++ j :: ys) = xs.headD j := by cases xs <;> rfl

theorem seek_plan (d : Directory l m start)
    (links : Links l m p (xs ++ l.index :: l.later))
    (away : l.index ∉ xs) :
    Plan l n start (afterCompare l (xs.headD l.index))
      (afterLink l m p (xs.headD l.index)) (scan l.index xs)
      .unlinked ((Write.mk (incoming l p xs) 8 (front l.later)).apply m) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.headD_nil, afterCompare, afterLink, if_true]
    exact .nil _ _
  | cons j rest ih =>
    have neither := not_or.mp (mt List.mem_cons.mpr away)
    have neq : j ≠ l.index := Ne.symm neither.1
    cases links with
    | cons _ valid _ _ tail =>
      have read := tail.front_eq.trans (front_append _ _ _)
      simp only [List.headD_cons, afterCompare, afterLink, if_neg neq, scan]
      exact .cons (.seek d valid read) (ih tail neither.2)

theorem unlink_plan (d : Directory l m start) :
    Plan l n start .index m
      (.index (l.prior.headD l.index) :: (scan l.index l.prior ++ [.clear]))
      .returned (finish l m) := by
  have removed := (erase_member (xs := l.prior) (ys := l.later) (i := l.index) d.unique).2
  have away : l.index ∉ l.prior := fun hit => removed (List.mem_append_left _ hit)
  have read := d.links.front_eq.trans (front_append l.prior l.later l.index)
  exact .cons (.index d read) ((seek_plan d d.links away).append (.cons .clear (.nil _ _)))

end Quic.StreamFree
