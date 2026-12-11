import Reference.QuicOnAck

namespace Quic.OnAck

theorem covers_iff (ack : Ack) (space pn : Nat) :
    ack.covers space pn = true ↔
      ack.space = space ∧ ∃ r ∈ ack.ranges, r.smallest ≤ pn ∧ pn ≤ r.largest := by
  simp [Ack.covers, Range.contains]

theorem largest_monotone (state : State) (space largest old : Nat)
    (prior : state.largestAcked space = some old) :
    (state.advanceLargest space largest).largestAcked space = some (max old largest) := by
  simp [State.advanceLargest, prior]

theorem largest_other (state : State) (space largest other : Nat) (different : other ≠ space) :
    (state.advanceLargest space largest).largestAcked other = state.largestAcked other := by
  simp [State.advanceLargest, different]

theorem first_handshake_zero (state : State) (prior : state.largestAcked 1 = none) :
    (state.advanceLargest 1 0).largestAcked 1 = some 0 := by
  simp [State.advanceLargest, prior]

theorem peer_validation_iff (state : State) :
    state.peerCompletedAddressValidation = true ↔
      state.isServer = true ∨ (∃ pn, state.largestAcked 1 = some pn) ∨
        state.handshakeConfirmed = true := by
  simp [State.peerCompletedAddressValidation, Option.isSome_iff_exists, or_assoc]

theorem finish_effects (state : State) (effects : List Effect) :
    (state.finish effects).effects =
      effects ++ ((if state.peerCompletedAddressValidation then [Effect.resetPTO] else []) ++
        [Effect.retime]) := by
  cases h : state.peerCompletedAddressValidation <;> simp [State.finish, h]

theorem finish_pto (state : State) (effects : List Effect) :
    (state.finish effects).state.ptoCount =
      if state.peerCompletedAddressValidation then 0 else state.ptoCount := by
  cases h : state.peerCompletedAddressValidation <;> simp [State.finish, h]

theorem no_sample_if_no_eliciting (state : State) (now : Nat) (ack : Ack) (largest : Nat)
    (newly : List SentPacket) (h : newly.any (·.packet.ackEliciting) = false) :
    state.updateRTT now ack largest newly = (state, []) := by
  simp [State.updateRTT, h]

theorem no_sample_if_no_new_largest (state : State) (now : Nat) (ack : Ack) (largest : Nat)
    (newly : List SentPacket)
    (h : newly.find? (fun p => p.packet.number == largest) = none) :
    state.updateRTT now ack largest newly = (state, []) := by
  simp [State.updateRTT, h]

theorem sample_from_frame_largest (state : State) (now : Nat) (ack : Ack) (largest : Nat)
    (newly : List SentPacket) (entry : SentPacket)
    (eliciting : newly.any (·.packet.ackEliciting) = true)
    (top : newly.find? (fun p => p.packet.number == largest) = some entry)
    (clock : now < DetectLoss.timerNone) (sent : entry.packet.timeSent ≤ now) :
    let latest := BitVec.ofNat 64 (now - entry.packet.timeSent)
    let delay := if ack.space = 2 then ack.delay else 0
    (state.updateRTT now ack largest newly).2 = [.sampleRTT latest delay] := by
  simp [State.updateRTT, eliciting, top, finiteTime, clock, sent]

theorem sample_has_finite_delta (now sent : Nat)
    (clock : now < DetectLoss.timerNone) (_ordered : sent ≤ now) :
    (BitVec.ofNat 64 (now - sent)).toNat = now - sent := by
  have h : now - sent < 2 ^ 64 := by
    unfold DetectLoss.timerNone at clock
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem window_underuse_suppresses_growth (state : State) (entry : SentPacket) :
    (state.growWindow true entry).congestion = state.congestion := by
  simp [State.growWindow, CCAckedRFC.transition]

theorem first_handshake_ack_without_pending (state : State) (now delay : Nat)
    (prior : state.largestAcked 1 = none) (client : state.isServer = false)
    (unconfirmed : state.handshakeConfirmed = false)
    (noPending : state.sent.filter (fun p => (Ack.mk 1 [⟨0, 0⟩] (BitVec.ofNat 64 delay)).covers
      p.packet.space p.packet.number) = []) :
    let result := reference state now ⟨1, [⟨0, 0⟩], BitVec.ofNat 64 delay⟩
    result.state.largestAcked 1 = some 0 ∧ result.state.ptoCount = state.ptoCount ∧
      result.effects = [.retime] := by
  simp [reference, State.peerCompletedAddressValidation, State.advanceLargest,
    prior, client, unconfirmed, noPending]

end Quic.OnAck
