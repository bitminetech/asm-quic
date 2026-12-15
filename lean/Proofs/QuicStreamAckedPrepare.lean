import Proofs.QuicStreamAckedSplice

namespace Quic.StreamAcked

open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesAdd
open Quic.StreamDropRx (readLE_agree read_write_eq)

variable {m u : Bytes} {s : Nat} {xs : List Interval} {r : Interval}

open Quic.StreamAcknowledged

structure Prepared (s : Nat) (m u : Bytes) (v : Option Interval) (a : Update) : Prop where
  writes : Changes s m u
  cap : (pending s u).length ≤ 6
  ordered : wellFormed (pending s u)
  logical : drain (frontier s u) (pending s u) = (a.frontier,a.retained)
  retry : v.toList = a.retransmit
  retryRange : ∀ omitted ∈ v, frontier s u < omitted.start ∧ omitted.start ≤ omitted.stop

theorem stageGap {f : BitVec 64} (atF : frontier s m = f)
    (eq : pending s m = xs) (canon : Canonical f xs) (valid : r.start ≤ r.stop)
    (full : (plan xs ⟨r,6⟩).1 = 1) (gap : f < r.start) :
    Prepared s m (prepare m s r).1 (prepare m s r).2 (acknowledge f xs r) := by
  obtain ⟨pre,last,h,n,out,kept,hi,v⟩ := overflow_gap canon valid full gap
  have sub : pre <+: xs := by rw [h];exact List.prefix_append _ _
  have wf : wellFormed pre :=
    ⟨fun x hx => canon.1.1 x (sub.subset hx),canon.1.2.sublist sub.sublist⟩
  obtain ⟨slot,mod,p,active⟩ := truncate_facts m s pre last (eq.trans h) n
  unfold prepare
  rw [eq,if_pos full,atF,if_neg (show ¬ r.start ≤ f by bv_omega)]
  dsimp only
  rw [slot,out]
  split
  next earlier =>
    obtain ⟨_,changes,ack,merged⟩ := second_fits active wf valid n
    simp only [if_pos earlier] at kept hi v ⊢
    refine ⟨mod.trans changes,?_,?_,?_,rfl,?_⟩
    · rw [merged];exact kept.2.1
    · rw [merged];exact kept.1
    · rw [ack,p,atF,merged,stopped kept.2.2]
    · intro x mem
      rw [Option.mem_some_iff] at mem
      subst x
      rw [ack,p,atF]
      exact ⟨hi,v⟩
  next latest =>
    simp only [if_neg latest] at kept hi v ⊢
    refine ⟨fun _ _ _ _ => rfl,?_,?_,?_,rfl,?_⟩
    · rw [eq];exact kept.2.1
    · rw [eq];exact kept.1
    · rw [atF,eq,stopped kept.2.2]
    · intro x mem
      rw [Option.mem_some_iff] at mem
      subst x
      rw [atF]
      exact ⟨hi,v⟩

theorem stage {f : BitVec 64} (atF : frontier s m = f)
    (eq : pending s m = xs) (canon : Canonical f xs) (valid : r.start ≤ r.stop) :
    Prepared s m (prepare m s r).1 (prepare m s r).2 (acknowledge f xs r) := by
  by_cases full : (plan xs ⟨r,6⟩).1 = 1
  · by_cases touch : r.start ≤ f
    · have cap : RangesRemove.count m (ranges s) ≤ 6 := by
        rw [← size_pending,eq]; exact canon.2.1
      let next := if f ≤ r.stop then r.stop else f
      obtain ⟨changes,ack,active⟩ := bump_facts m s next cap
      have later : ∀ x ∈ xs, next < x.start := by
        obtain ⟨a,b,h,_,early,late,_⟩ := full_decomposition canon.1 valid canon.2.1 full
        intro x hx
        have hi := canon.2.2 x hx
        have le := canon.1.1 x hx
        rw [h,List.mem_append] at hx
        rcases hx with left | right
        · have low := early x left
          bv_omega
        · have high := late x right
          dsimp only [next]
          split <;> bv_omega
      unfold prepare
      rw [eq,if_pos full,atF,full_contiguous canon valid full touch]
      dsimp only
      rw [if_pos touch]
      refine ⟨changes,?_,?_,?_,rfl,by simp⟩
      · rw [active,eq];exact canon.2.1
      · rw [active,eq];exact canon.1
      · rw [ack,active,eq,stopped later]
    · exact stageGap atF eq canon valid full (by bv_omega)
  · obtain ⟨_,size,order⟩ := accepted canon.1 valid canon.2.1 full
    obtain ⟨changes,ack,active⟩ := add_facts eq canon.1 valid canon.2.1 full
    have sm := drain_small f _ size
    unfold prepare acknowledge
    rw [eq,if_neg full]
    dsimp only
    refine ⟨changes,?_,?_,?_,?_,by simp⟩
    · rw [active];exact size
    · rw [active];exact order
    · rw [ack,atF,active,sm.1]
    · rw [sm.2];rfl

end Quic.StreamAcked
