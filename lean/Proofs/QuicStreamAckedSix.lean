import Proofs.QuicStreamAckedPolicy
import Proofs.QuicStreamAckedRelocate

namespace Quic.StreamAcked.Registered

open Quic.HeapAlloc (Bytes)
open Quic.StreamAdvance (pending frontier ranges)
open Quic.RangesAdd (readWord Interval wellFormed plan)

variable {p : Buffers} {m u : Bytes} {s : Nat} {r : Interval} {xs : List Interval}

/-- For an overflowing insertion, the displaced slot and the smaller array
    both have descriptions using just the public list. -/
def sixth (xs : List Interval) : Interval := xs[5]?.getD ⟨0,0⟩

theorem six_facts (eq : pending s m = xs) (wf : wellFormed xs)
    (count : xs.length ≤ 6) (valid : r.start ≤ r.stop) (reject : (plan xs ⟨r,6⟩).1 = 1) :
    lastSlot m s = sixth xs ∧ pending s (truncate m s) = xs.take 5 ∧
    wellFormed (xs.take 5) ∧ (xs.take 5).length ≤ 6 := by
  obtain ⟨_,_,_,size,_⟩ := full_decomposition wf valid count reject
  obtain ⟨pre,last,split,n⟩ := split_six xs size
  have sub : pre <+: xs := by rw [split]; exact List.prefix_append _ _
  have ordered : wellFormed pre :=
    ⟨fun x hx => wf.1 x (sub.subset hx),wf.2.sublist sub.sublist⟩
  obtain ⟨slot,_,_,active⟩ := truncate_facts m s pre last (eq.trans split) n
  have take : xs.take 5 = pre := by rw [split,← n];simp
  rw [slot,active,take]
  refine ⟨?_,rfl,ordered,by omega⟩
  simp [sixth,split,n]

theorem View.last_pair (h : View p u m) (fit : s + 352 ≤ p.extent) (atLast : lastSlot m s = r) :
    readWord u (s+288) = r.start ∧ readWord u (s+296) = r.stop := by
  rw [← atLast,h.word (by omega : s+288+8 ≤ p.extent),h.word (by omega : s+296+8 ≤ p.extent)]
  exact ⟨rfl,rfl⟩

theorem View.truncated (h : View p u m) (s : Nat) : View p (truncate u s) (truncate m s) :=
  h.write _

theorem one_iff (a : UInt64) : a.toBitVec = 1 ↔ a = 1 := by
  constructor
  · intro eq
    exact UInt64.toBitVec_inj.mp eq
  · rintro rfl; rfl

theorem no_change (eq : pending s m = xs) (reject : (plan xs ⟨r,6⟩).1 = 1) :
    add m s r = m := by
  unfold add
  rw [eq,rejected_plan reject]

end Quic.StreamAcked.Registered
