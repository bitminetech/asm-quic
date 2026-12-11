import Requirements.QuicRecordGone

namespace Quic.RecordGone

theorem status_ok (runFrame : Bytes → FrameCall → Bytes) (state input : Bytes) :
    (retire runFrame state input).2 = 0 := rfl

theorem call_count (state : Bytes) (req : Request) :
    (frameCalls state req).length = frameCount (info state req) := by
  simp [frameCalls]

theorem calls_in_order (state : Bytes) (req : Request) (index : Nat)
    (h : index < (frameCalls state req).length) :
    ExpectedFrameAt state req index (frameCalls state req)[index] := by
  simp [frameCalls, ExpectedFrameAt]

theorem frame_in_record (state input : Bytes) (stateSize index : Nat)
    (h : Entry state input stateSize)
    (k : index < (frameCalls state (request input)).length) :
    let call := (frameCalls state (request input))[index]
    Inside stateSize call.reference 16 := by
  let req := request input
  have ordered := (calls_in_order state req index k).2.2.1
  rw [call_count] at k
  obtain ⟨_, _, _, _, _, _, _, ⟨aligned, extent⟩, _, _, _, _, _, _, _, _, _, maxFrames⟩ := h
  simp only
  rw [ordered]
  dsimp [req] at *
  constructor <;> omega

private theorem putWord_preserves (bytes : Bytes) (offset value i : Nat)
    (h : i < offset ∨ offset + 8 ≤ i) :
    putWord bytes offset value i = bytes i := by
  simp [putWord, show ¬ (offset ≤ i ∧ i < offset + 8) by omega]

/-- Reads of outside bytes agree with the entry state after local accounting. -/
theorem account_preserves (state : Bytes) (req : Request) (i : Nat)
    (record : i < req.record + 16 ∨ req.record + 24 ≤ i)
    (flight : i < flightOffset req ∨ flightOffset req + 8 ≤ i)
    (eliciting : let off := elicitingOffset req (info state req)
                 i < off ∨ off + 8 ≤ i) :
    account state req i = state i := by
  unfold account
  split
  · rw [putWord_preserves _ _ _ _ eliciting]
    split
    · rw [putWord_preserves _ _ _ _ flight, putWord_preserves _ _ _ _ (by omega)]
    · rw [putWord_preserves _ _ _ _ (by omega)]
  · split
    · rw [putWord_preserves _ _ _ _ flight, putWord_preserves _ _ _ _ (by omega)]
    · rw [putWord_preserves _ _ _ _ (by omega)]

end Quic.RecordGone
