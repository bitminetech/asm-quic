import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveWalk

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


variable {l : Layout a} {m m' u : Bytes} {s s' t : Phase} {xs ys : List Part}

theorem Walk.append (h : Walk l s m xs s' m') (other : Walk l s' m' ys t u) :
    Walk l s m (xs ++ ys) t u := by
  induction h with
  | nil => exact other
  | step head _ ih => exact .step head (ih other)

theorem Walk.one {p : Part} (h : Move l s m p t u) : Walk l s m [p] t u := .step h .nil

theorem walkSeries {l : Layout a} {f : Nat → Part} {phase : Nat → Phase} {mem : Nat → Bytes}
    {n : Nat} (each : ∀ i < n, Move l (phase i) (mem i) (f i) (phase (i+1)) (mem (i+1))) :
    Walk l (phase 0) (mem 0) (series f 0 n) (phase n) (mem n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have decomp : series f 0 (n+1) = series f 0 n ++ [f n] := by
      simp [series,List.range'_concat]
    rw [decomp]
    exact (ih (fun i hi => each i (by omega))).append (.one (each n (by omega)))

attribute [local irreducible] readLE

theorem readTime (l : Layout a) {i : Nat} (hi : i < a.ring.length) : a.ring[i].time < 2^64 := by
  rw [← l.slots i hi]
  simp only [endpoint]
  have h := StreamDropRx.readLE_bound a.readByte (recordAt a l.cap l.head i+8) 8
  rw [show 256^8 = 2^64 by decide] at h
  exact h

theorem timeWalk (l : Layout a) {t : Nat} (hit : cutoff a.ring = some t) (small : t < 2^64) :
    let n := beforeTime t (geometry l).times
    Walk l (.history t 0) a.readByte
      (series .older 0 n ++ (if n = (geometry l).times.length then [.endHistory] else [.cutoff n]))
      .count a.readByte := by
  let n := beforeTime t (geometry l).times
  have len : (geometry l).times.length = a.history.entries.length := List.length_map _
  obtain ⟨bound,earlier,after⟩ := throughTimes t (geometry l).times
  change n ≤ _ at bound
  have skipped : (geometry l).skipped = n := by
    unfold Geometry.skipped
    rw [show cutoff (geometry l).ring = some t from hit];rfl
  have walk : Walk l (.history t 0) a.readByte (series .older 0 n)
      (.history t n) a.readByte := by
    apply walkSeries (phase := .history t) (mem := fun _ => a.readByte)
    intro i hi
    have lt := Nat.lt_of_lt_of_le hi bound
    have early := earlier i lt hi
    refine .older (by omega) ?_ small
    simpa only [geometry,List.getElem_map] using early
  apply walk.append
  split
  · rename_i last
    have eq : n = a.history.entries.length := last.trans len
    rw [eq]
    exact .one (.endHistory hit (skipped.trans eq))
  · rename_i more
    have lt : n < (geometry l).times.length := Nat.lt_of_le_of_ne bound more
    refine .one (.cutoff hit (by omega) ?_ small skipped)
    have atCutoff := after lt
    simpa only [geometry,List.getElem_map,n] using atCutoff

theorem searchWalk (l : Layout a) :
    Walk l (.ring 0) a.readByte (geometry l).search .count a.readByte := by
  let n := ringScan a.ring
  obtain ⟨bound,early,yes,none⟩ := throughRing a.ring
  have prefixWalk : Walk l (.ring 0) a.readByte (series .ringNext 0 n) (.ring n) a.readByte :=
    walkSeries (phase := .ring) (mem := fun _ => a.readByte) (fun i hi =>
      .next (Nat.lt_of_lt_of_le hi bound) (early i _ hi))
  unfold Geometry.search
  apply prefixWalk.append
  by_cases last : n = a.ring.length
  · rw [show cutoff (geometry l).ring = Option.none from none last,last]
    exact .one (.endRing (none last))
  · have lt := Nat.lt_of_le_of_ne bound last
    obtain ⟨hit,eq⟩ := yes lt
    rw [show cutoff (geometry l).ring = _ from eq]
    exact .step (.found lt hit) (timeWalk l eq (readTime l lt))

theorem transferWalk (l : Layout a) {d c : Nat} (plan : CopyPlan a m d)
    (hd : d < 2^64) (hc : c < 2^64) :
    Walk l (.compare d c) m ((geometry l).transfer d)
      (if d = payload a.historyBlock then .success else .release)
      (publish (compact a m d) (descriptor a l.cap) d c (retained a).length) := by
  unfold Geometry.transfer
  refine Walk.append ?_ (.one (.publish hd hc))
  split
  · rename_i eq
    exact .one (.skip plan eq)
  · rename_i ne
    have moves : Walk l (.copying d c 0) m (series (.move d) 0 (geometry l).count)
        (.copying d c (retained a).length) (compact a m d) := by
      have run := walkSeries (l := l) (phase := .copying d c) (mem := fun i => progress a m d (24*i))
        (f := .move d) (n := (retained a).length) (fun _ hi => .copy plan hi)
      simp only [Nat.mul_zero,beginCopy] at run
      rw [(scanCount l).1]
      exact run
    exact .step (.move plan ne) (.step .setup (moves.append (.one (.finish plan))))

end Quic.HistoryReserve.Registered
