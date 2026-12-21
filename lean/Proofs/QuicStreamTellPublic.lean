import Expected.QuicStreamTellPublic
import Proofs.QuicStreamTell

namespace Quic.StreamTell

variable (q : Request) (s : State)

@[simp] theorem maskSize (e : Notice) : e.mask.size = e.size := by
  cases e <;> simp [Notice.mask, Notice.size]

@[simp] theorem maskAppend (e : Notice) :
    (append s e).mask = append s.mask e.mask := by
  simp [State.mask, append]

@[simp] theorem maskFlags (w : Word) : (setFlags s w).mask = setFlags s.mask w := rfl
@[simp] theorem flagsMask : flags s.mask = flags s := rfl
@[simp] theorem roomMask : room q.mask s.mask = room q s := rfl

theorem maskReplenish : (replenish q s).mask = replenish q.mask s.mask := by
  simp [replenish, State.mask, Request.mask]
  split <;> rfl

theorem maskFinish : (finish q s).mask = finish q.mask s.mask := by
  let t := {s with credit := StreamCredit.reference q.windows s.credit}
  change (if complete (flags t) then
    {(if flags t &&& 1 = 0 then replenish q t else t) with freed := true} else t).mask =
    if complete (flags t) then
      {(if flags t &&& 1 = 0 then replenish q.mask t.mask else t.mask) with freed := true} else t.mask
  split
  · split
    · rw [← maskReplenish]; rfl
    · rfl
  · rfl

theorem maskAck : (acknowledge q s).mask = acknowledge q.mask s.mask := by
  unfold acknowledge
  rw [show q.mask.acked = q.acked from rfl, show s.mask.ackTold = s.ackTold from rfl, roomMask]
  split
  · exact maskFinish _ _
  split
  · rfl
  rw [maskFinish]
  exact congrArg (finish q.mask) (by
    simp [State.mask, append, Notice.mask])

theorem maskReset : (reset q s).mask = reset q.mask s.mask := by
  unfold reset
  rw [flagsMask, roomMask]
  split
  · exact maskAck _ _
  split
  · rfl
  rw [maskAck, maskFlags, maskAppend]
  rfl

theorem maskFinal : (finalSize q s).mask = finalSize q.mask s.mask := by
  unfold finalSize
  rw [flagsMask, roomMask, show s.mask.credit = s.credit from rfl]
  split
  · exact maskReset _ _
  split
  · rfl
  rw [maskReset, maskFlags, maskAppend]
  rfl

theorem maskTake (x : Segment) (n : Nat) :
    (takeData s x n).mask = takeData s.mask x.mask n := by
  simp [State.mask, takeData, Segment.mask, append, Notice.mask, Notice.size,
    List.take_replicate]

theorem maskRetain (x : Segment) (n : Nat) :
    (retain x n).mask = retain x.mask n := by
  simp [retain, Segment.mask, List.drop_replicate]

theorem maskReceive (xs : List Segment) :
    (receive q s xs).mask = receive q.mask s.mask (xs.map Segment.mask) := by
  induction xs generalizing s with
  | nil => exact maskFinal _ _
  | cons x xs ih =>
    rw [List.map_cons, receive, receive, roomMask,
      show x.mask.offset = x.offset from rfl, show s.mask.credit = s.credit from rfl]
    split
    · exact maskFinal _ _
    split
    · rfl
    simp only [show x.mask.data.length = x.data.length by simp [Segment.mask]]
    let n := min x.data.length (room q s / 8 * 8 - 32)
    have ht := maskTake s x n
    change State.mask (if n < x.data.length then _ else _) = if n < x.data.length then _ else _
    split
    · change {takeData s x n with queue := retain x n :: xs}.mask =
        {takeData s.mask x.mask n with queue := retain x.mask n :: xs.map Segment.mask}
      rw [← ht, ← maskRetain]
      rfl
    · rw [ih]
      exact congrArg (fun t => receive q.mask t (xs.map Segment.mask)) (by
        simp only [n] at ht
        rw [← ht]
        rfl)

theorem maskReference : (reference q s).mask = reference q.mask s.mask := by
  unfold reference
  rw [flagsMask, roomMask, show q.mask.id = q.id from rfl]
  split
  · exact maskReceive _ _ _
  split
  · rfl
  split
  · rfl
  rw [maskReceive, maskFlags, maskAppend]
  rfl

theorem sameSchedule {a b : Request} {x y : State} (inputs : a.mask = b.mask)
    (before : x.mask = y.mask) :
    (reference a x).mask = (reference b y).mask := by
  rw [maskReference, maskReference, inputs, before]

end Quic.StreamTell
