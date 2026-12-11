import Requirements.QuicDetectLoss

namespace Quic.DetectLoss

theorem delay_split (r : Nat) : 9 * r / 8 = r + r / 8 := by
  omega

theorem age_cutoff (now delay sent : Nat) :
    sent + delay ≤ now ↔ delay ≤ now ∧ sent ≤ now - delay := by
  omega

theorem packet_gap (largest number : Nat) (h : number ≤ largest) :
    number + 3 ≤ largest ↔ 3 ≤ largest - number := by
  omega

theorem none_when_no_acked (space now latestRTT smoothedRTT : Nat) (packets : List Packet) :
    detectAndRemove space now latestRTT smoothedRTT none packets = ⟨[], none⟩ := rfl

theorem lost_iff (space now latestRTT smoothedRTT largestAcked : Nat)
    (packets : List Packet) (p : Packet) :
    p ∈ (detectAndRemove space now latestRTT smoothedRTT (some largestAcked) packets).lost ↔
    NewlyLost space now latestRTT smoothedRTT largestAcked packets p := by
  simp [detectAndRemove, eligible, isLost, NewlyLost, ThresholdLoss,
    lossDelay, kGranularity, kPacketThreshold]
  grind

private theorem earliest_fold (ts : List Nat) (acc : Option Nat) :
    EarliestDeadline (fun t => t ∈ ts ∨ acc = some t) (ts.foldl earliest acc) := by
  induction ts generalizing acc with
  | nil =>
    cases acc <;> simp [EarliestDeadline]
  | cons head tail ih =>
    have h := ih (earliest acc head)
    cases he : tail.foldl earliest (earliest acc head) with
    | none =>
      rw [he] at h
      exact False.elim (h (min (acc.getD head) head) (Or.inr (by cases acc <;> simp [earliest])))
    | some value =>
      rw [he] at h
      simp only [List.foldl_cons, he, EarliestDeadline] at *
      obtain ⟨mem, minimum⟩ := h
      refine ⟨?_, ?_⟩
      · rcases mem with tailMem | eqHead
        · exact Or.inl (List.mem_cons_of_mem _ tailMem)
        · cases acc with
          | none =>
            simp [earliest] at eqHead
            exact Or.inl (by simp [eqHead])
          | some a =>
            simp [earliest] at eqHead
            by_cases ha : a ≤ head
            · exact Or.inr (by simp [← eqHead, Nat.min_eq_left ha])
            · exact Or.inl (by simp [← eqHead, Nat.min_eq_right (by omega : head ≤ a)])
      · intro t ht
        rcases ht with listMem | eqAcc
        · rcases List.mem_cons.mp listMem with rfl | tailMem
          · cases acc with
            | none => exact minimum _ (Or.inr rfl)
            | some a =>
              have bound := minimum (min a t) (Or.inr rfl)
              exact Nat.le_trans bound (Nat.min_le_right _ _)
          · exact minimum _ (Or.inl tailMem)
        · subst acc
          exact Nat.le_trans (minimum (min t head) (Or.inr rfl)) (Nat.min_le_left _ _)

theorem timer_is_earliest (space now latestRTT smoothedRTT largestAcked : Nat)
    (packets : List Packet) :
    EarliestDeadline (PendingDeadline space now latestRTT smoothedRTT largestAcked packets)
      (detectAndRemove space now latestRTT smoothedRTT (some largestAcked) packets).lossTime := by
  simp only [detectAndRemove]
  let delay := lossDelay latestRTT smoothedRTT
  let consider := packets.filter (eligible space largestAcked)
  let pending := consider.filter (fun p => !(isLost now delay largestAcked p))
  change EarliestDeadline _ (pending.foldl (fun acc p => earliest acc (p.timeSent + delay)) none)
  rw [← List.foldl_map]
  have eq : (PendingDeadline space now latestRTT smoothedRTT largestAcked packets) =
      (fun t => t ∈ pending.map (fun p => p.timeSent + delay) ∨ (none : Option Nat) = some t) := by
    funext t
    apply propext
    simp [PendingDeadline, pending, consider, delay, eligible, isLost, ThresholdLoss, lossDelay,
      kGranularity, kPacketThreshold, and_assoc]
    grind
  rw [eq]
  exact earliest_fold _ _

theorem encoded_none_iff (t : Nat) :
    encodeLossTime (some t) = timerNone ↔ timerNone ≤ t := by
  simp only [encodeLossTime]
  omega

end Quic.DetectLoss
