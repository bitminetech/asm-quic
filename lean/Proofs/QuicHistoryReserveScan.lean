import Expected.QuicHistoryReserveGeometry
import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveBuffer

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


variable {i t : Nat}

theorem throughRing (xs : List Endpoint) :
    ringScan xs ≤ xs.length ∧
    (∀ i (lt : i < xs.length), i < ringScan xs → qualified xs[i] = false) ∧
    (∀ h : ringScan xs < xs.length, qualified xs[ringScan xs] = true ∧
      cutoff xs = some xs[ringScan xs].time) ∧
    (ringScan xs = xs.length → cutoff xs = none) := by
  induction xs with
  | nil => simp [ringScan,cutoff]
  | cons x xs ih =>
    by_cases yes : (x.live && x.ackEliciting) = true
    · simp [ringScan,cutoff,yes,qualified]
    simp only [ringScan,cutoff,yes,if_false,List.length_cons]
    refine ⟨Nat.succ_le_succ ih.1,?_,fun hi => ?_,fun eq => ih.2.2.2 (Nat.succ.inj eq)⟩
    · intro j lt hj
      cases j with
      | zero => simpa [qualified] using yes
      | succ j => exact ih.2.1 j (Nat.lt_of_succ_lt_succ lt) (Nat.lt_of_succ_lt_succ hj)
    · exact ih.2.2.1 (Nat.lt_of_succ_lt_succ hi)

theorem throughTimes (t : Nat) (xs : List Nat) :
    beforeTime t xs ≤ xs.length ∧
    (∀ i (lt : i < xs.length), i < beforeTime t xs → xs[i] < t) ∧
    (∀ h : beforeTime t xs < xs.length, t ≤ xs[beforeTime t xs]) := by
  induction xs with
  | nil => simp [beforeTime]
  | cons x xs ih =>
    by_cases early : x < t
    · simp only [beforeTime,early,if_true,List.length_cons]
      refine ⟨Nat.succ_le_succ ih.1,?_,fun hi => ih.2.2 (Nat.lt_of_succ_lt_succ hi)⟩
      intro i lt hi
      cases i with
      | zero => exact early
      | succ j => exact ih.2.1 j (Nat.lt_of_succ_lt_succ lt) (Nat.lt_of_succ_lt_succ hi)
    · simp [beforeTime,early,Nat.le_of_not_gt early]

theorem cutoffEq (xs : List Endpoint) : cutoff xs = firstQualified xs := by
  induction xs <;> simp_all [cutoff,firstQualified,qualified]

theorem skipCount (xs : List Entry) (t : Nat) :
    beforeTime t (xs.map Entry.time) + (xs.dropWhile (fun e => decide (e.time < t))).length =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases early : x.time < t
    · simp only [List.map_cons,beforeTime,early,if_true,List.dropWhile_cons,decide_eq_true_eq,
        List.length_cons];omega
    · simp [beforeTime,early]

theorem scanCount (l : Layout a) :
    (geometry l).count = (retained a).length ∧
    ((geometry l).count ≠ 0 → (geometry l).source = keptStart a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ring,hist,_⟩ := l.admitted
  have eq := scans_retain_mandatory_suffix ring hist
  simp only [Geometry.count,Geometry.skipped,Geometry.source,geometry,cutoffEq,
    keptStart,retained,List.length_map]
  cases found : firstQualified a.ring <;> rw [found] at eq
  · simp [← eq]
  · rename_i t
    have h := skipCount a.history.entries t
    simp only [← eq,Option.isSome_some,Option.elim_some,if_true]
    exact ⟨by omega,fun _ => by omega⟩

theorem scanSource (l : Layout a) :
    (geometry l).source + 24*(retained a).length ≤ a.bytes := by
  by_cases zero : (geometry l).count = 0
  · have h := (oldBounds l).1
    have k := (historySpace l).1
    have le : (geometry l).skipped ≤ a.history.entries.length := by
      simp only [geometry,Geometry.skipped]
      cases cutoff a.ring with
      | none => exact Nat.zero_le _
      | some t => simpa using (throughTimes t (a.history.entries.map Entry.time)).1
    have eq := (scanCount l).1
    change payload a.historyBlock + 24*(geometry l).skipped + _ ≤ _
    omega
  · rw [(scanCount l).2 zero]
    exact (inPlace l).source

theorem trailerFits (l : Layout a) : descriptor a l.cap + 24 ≤ a.bytes := by
  have tr := l.trailer
  obtain ⟨_,_,heap,_,_,_,sent,_⟩ := l.admitted
  unfold Extent.Fits at heap sent
  unfold descriptor
  omega

theorem recordFits (l : Layout a) (hi : i < a.ring.length) :
    recordAt a l.cap l.head i + 128 ≤ descriptor a l.cap := by
  have := l.occupied
  have := Nat.mod_lt (l.head+i) (show 0 < l.cap by omega)
  unfold recordAt descriptor
  omega

theorem recordWrap (l : Layout a) (hi : i < a.ring.length) :
    recordAt a l.cap l.head (i+1) =
      if recordAt a l.cap l.head i + 128 = descriptor a l.cap then
        a.sentBlock.start+16 else recordAt a l.cap l.head i + 128 := by
  have := l.occupied
  have := Nat.mod_lt (l.head+i) (show 0 < l.cap by omega)
  unfold recordAt descriptor
  rw [← Nat.add_assoc,← Nat.mod_add_mod]
  split
  · rw [show (l.head + i) % l.cap + 1 = l.cap by omega,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show (l.head+i)%l.cap + 1 < l.cap by omega)];omega

end Quic.HistoryReserve.Registered
