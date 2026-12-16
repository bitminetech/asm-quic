import Expected.QuicDetectLossDecisions
import Expected.QuicDetectLossScan
import Proofs.QuicDetectLossArithmetic
import Proofs.QuicDetectLossHistory

namespace Quic.DetectLoss

theorem prefix_zero (input : Expected.Input) :
    prefixResult input 0 = ⟨[], none⟩ ∧ prefixCursor input 0 = (input.history, none) := by
  have empty : prefixResult input 0 = ⟨[], none⟩ := by
    cases largest : input.largestAcked <;> simp [prefixResult, prefixPackets, detectAndRemove, largest]
  exact ⟨empty, by cases first : input.firstRTT <;> simp [prefixCursor, empty, first]⟩

/-- One occupied slot extends the RFC result by its live packet, if present. -/
def appendSlotResult (input : Expected.Input) (result : Result) (slot : Expected.Slot) : Result :=
  match input.largestAcked, slot.live with
  | some largest, some packet =>
    let delay := lossDelay input.latestRTT input.smoothedRTT
    if eligible input.space largest packet then
      if isLost input.now delay largest packet then
        ⟨result.lost ++ [packet], result.lossTime⟩
      else
        ⟨result.lost, earliest result.lossTime (packet.timeSent + delay)⟩
    else result
  | _, _ => result

theorem prefixResult_succ (input : Expected.Input) (index : Nat) (slot : Expected.Slot)
    (slotAt : input.occupied[index]? = some slot) :
    prefixResult input (index + 1) = appendSlotResult input (prefixResult input index) slot := by
  have taken : input.occupied.take (index + 1) = input.occupied.take index ++ [slot] := by
    rw [List.take_add_one, slotAt]
    rfl
  unfold prefixResult prefixPackets
  rw [taken, List.filterMap_append]
  cases largest : input.largestAcked with
  | none => simp [detectAndRemove, appendSlotResult, largest]
  | some number =>
    cases live : slot.live with
    | none => simp [detectAndRemove, appendSlotResult, largest, live]
    | some packet =>
      cases included : eligible input.space number packet <;>
        cases lost : isLost input.now (lossDelay input.latestRTT input.smoothedRTT) number packet <;>
        simp [detectAndRemove, appendSlotResult, largest, live, included, lost, List.filter_append]

theorem prefix_no_loss (input : Expected.Input) (index : Nat) (slot : Expected.Slot)
    (slotAt : input.occupied[index]? = some slot)
    (notLost : ∀ packet, slot.live = some packet → clearSlot input packet = false) :
    (prefixResult input (index + 1)).lost = (prefixResult input index).lost ∧
      prefixCursor input (index + 1) = prefixCursor input index := by
  have lostUnchanged : (prefixResult input (index + 1)).lost = (prefixResult input index).lost := by
    rw [prefixResult_succ input index slot slotAt]
    cases largest : input.largestAcked with
    | none => simp [appendSlotResult, largest]
    | some number =>
      cases live : slot.live with
      | none => simp [appendSlotResult, largest, live]
      | some packet =>
        have notLostPacket := notLost packet live
        cases incl : eligible input.space number packet <;>
          cases lost : isLost input.now (lossDelay input.latestRTT input.smoothedRTT) number packet <;>
          simp [clearSlot, largest, incl, lost] at notLostPacket <;>
          simp [appendSlotResult, largest, live, incl, lost]
  exact ⟨lostUnchanged, by unfold prefixCursor; rw [lostUnchanged]⟩

theorem prefix_pending_timer (input : Expected.Input) (index : Nat) (slot : Expected.Slot)
    (largest : Nat) (packet : Packet) (latest smooth timer sent : Word)
    (slotAt : input.occupied[index]? = some slot) (hasLargest : input.largestAcked = some largest)
    (live : slot.live = some packet) (included : eligible input.space largest packet = true)
    (pending : isLost input.now (lossDelay input.latestRTT input.smoothedRTT) largest packet = false)
    (latestValue : latest.toNat = input.latestRTT) (smoothValue : smooth.toNat = input.smoothedRTT)
    (sentValue : sent.toNat = packet.timeSent)
    (timerValue : timer.toNat = encodeLossTime (prefixResult input index).lossTime) :
    (retainDeadline latest smooth timer sent).toNat = encodeLossTime (prefixResult input (index + 1)).lossTime := by
  rw [prefixResult_succ input index slot slotAt]
  simpa [appendSlotResult, hasLargest, live, included, pending, latestValue, smoothValue, sentValue]
    using retainDeadline_correct latest smooth timer sent (prefixResult input index).lossTime timerValue

theorem prefix_lost (input : Expected.Input) (index : Nat) (slot : Expected.Slot) (packet : Packet)
    (slotAt : input.occupied[index]? = some slot) (live : slot.live = some packet)
    (lost : clearSlot input packet = true) :
    (prefixResult input (index + 1)).lost = (prefixResult input index).lost ++ [packet] ∧
    (prefixResult input (index + 1)).lossTime = (prefixResult input index).lossTime ∧
    latestInFlightLoss (prefixResult input (index + 1)).lost =
      (if packet.inFlight then max (latestInFlightLoss (prefixResult input index).lost) packet.timeSent
       else latestInFlightLoss (prefixResult input index).lost) ∧
    prefixCursor input (index + 1) =
      (if packet.ackEliciting && input.firstRTT.any (· < packet.timeSent) then
        cursorStep (prefixCursor input index) packet.timeSent
       else prefixCursor input index) := by
  have result : prefixResult input (index + 1) =
      ⟨(prefixResult input index).lost ++ [packet], (prefixResult input index).lossTime⟩ := by
    rw [prefixResult_succ input index slot slotAt]
    cases largest : input.largestAcked with
    | none => simp [clearSlot, largest] at lost
    | some number =>
      have facts := Bool.and_eq_true_iff.mp (by simpa [clearSlot, largest] using lost)
      simp [appendSlotResult, largest, live, facts.1, facts.2]
  refine ⟨congrArg Result.lost result, by rw [result], ?_, ?_⟩
  · simp [result, latestInFlightLoss, List.foldl_append]
  · simp only [prefixCursor, result]
    cases input.firstRTT with
    | none => simp
    | some first =>
      cases use : packet.ackEliciting && decide (first < packet.timeSent) <;>
        simp [List.filter_append, use, List.foldl_append]

theorem prefix_complete (input : Expected.Input) :
    prefixResult input input.occupied.length = scanResult input := by
  simp only [prefixResult, prefixPackets, List.take_length, scanResult]

theorem lost_chronological (input : Expected.Input)
    (ordered : (input.occupied.filterMap Expected.Slot.live).Pairwise
      (fun a b => a.timeSent ≤ b.timeSent)) :
    (scanResult input).lost.Pairwise (fun a b => a.timeSent ≤ b.timeSent) := by
  unfold scanResult detectAndRemove
  cases input.largestAcked with
  | none => exact List.Pairwise.nil
  | some largest =>
    exact (ordered.filter (eligible input.space largest)).filter
      (isLost input.now (lossDelay input.latestRTT input.smoothedRTT) largest)

/-- At exhaustion the one-pass history cursor agrees with the pairwise
reference, using only the two entry ordering requirements. -/
theorem cursor_complete (input : Expected.Input)
    (history : input.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent))
    (live : (input.occupied.filterMap Expected.Slot.live).Pairwise
      (fun a b => a.timeSent ≤ b.timeSent)) :
    bestSpan (prefixCursor input input.occupied.length).2 =
      persistentCongestionSpan input.firstRTT input.history (scanResult input).lost := by
  rw [← cursorSpan_correct _ _ _ history (lost_chronological input live)]
  unfold prefixCursor
  rw [prefix_complete]
  cases input.firstRTT with
  | none => rfl
  | some first =>
    simp only [cursorSpan]
    generalize (List.foldl cursorStep _ _) = state
    cases state.2 <;> rfl

end Quic.DetectLoss
