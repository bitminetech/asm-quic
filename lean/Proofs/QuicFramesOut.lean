import Reference.QuicFramesOut
import Proofs.QuicAppFrames
import Proofs.QuicAckFrameBounds

namespace Quic.FramesOut

variable {q : Request} {s : State} {start offset : Nat}

structure Valid (q : Request) (s : State) : Prop where
  cursor : q.start ≤ 1184
  empty : s.app.wire = []
  count : s.app.gate.referenceCount.toNat ≤ AddRef.capacity
  crypto : s.sent.toNat ≤ q.crypto.length
  ranges : ∀ first rest, q.ranges = first :: rest → AckFrame.Valid (ackInput q first rest)

structure Within (q : Request) (start offset : Nat) (s : State) : Prop where
  room : q.start + s.app.wire.length ≤ 1184
  count : s.app.gate.referenceCount.toNat ≤ AddRef.capacity
  sent : start ≤ s.app.connSent
  credit : s.app.connSent ≤ max start q.application.connMax
  monotone : offset ≤ s.sent.toNat
  available : s.sent.toNat ≤ q.crypto.length

theorem Valid.initial (h : Valid q s) : Within q s.app.connSent s.sent.toNat s :=
  ⟨by simpa [h.empty] using h.cursor,h.count,Nat.le_refl _,Nat.le_max_left _ _,Nat.le_refl _,h.crypto⟩

theorem Valid.ackFits (h : Valid q s) : q.start + (ackBytes q s).length ≤ 1184 := by
  unfold ackBytes
  cases e : q.ranges with
  | nil => exact h.cursor
  | cons first rest =>
    simp only
    have a := h.ranges first rest e
    split
    · by_cases ok : 40 ≤ AckFrame.room (ackInput q first rest)
      · rw [AckFrame.encoded a ok]
        exact (AckFrame.payload_fits a ok).2.2
      · rw [AckFrame.reference,if_pos (Nat.lt_of_not_ge ok)]
        exact h.cursor
    · exact h.cursor

theorem Valid.ack (h : Valid q s) : Within q s.app.connSent s.sent.toNat (FramesOut.ack q s) := by
  unfold FramesOut.ack
  dsimp only
  split
  · exact h.initial
  · exact ⟨h.ackFits,h.count,Nat.le_refl _,Nat.le_max_left _ _,Nat.le_refl _,h.crypto⟩

theorem closeSize (q : Request) (flags : UInt64) : (closeBytes q flags).length ≤ 11 := by
  have lim : (Vput.encode q.error q.errorBound).length ≤ 8 := AckFrame.length_le _
  unfold closeBytes
  split
  · simp only [List.length_cons,List.length_append,List.length_nil]; omega
  · split
    · simp only [List.length_cons,List.length_append,List.length_nil]; omega
    · decide

theorem Within.closing (h : Within q start offset s) :
    Within q start offset (FramesOut.closing q s) := by
  unfold FramesOut.closing
  split
  · next ok =>
    refine ⟨?_,h.count,h.sent,h.credit,h.monotone,h.available⟩
    change q.start + (closeBytes q s.app.flags).length ≤ 1184
    have := ok.2
    unfold State.room at this
    have := closeSize q s.app.flags
    omega
  · exact h

theorem cryptoSize (q : Request) (s : State) (a : s.sent.toNat < q.crypto.length) :
    (cryptoBytes q s a).length ≤ 11 + amount q s := by
  have lim : (Vput.encode s.sent (by have := q.cryptoBound; omega)).length ≤ 8 := AckFrame.length_le _
  simp only [cryptoBytes,List.length_cons,List.length_append,Vput2.encode_bytes,List.length_nil,
    List.length_take,List.length_drop]
  omega

theorem sentAdvance (q : Request) (s : State) (a : s.sent.toNat ≤ q.crypto.length) :
    (s.sent + UInt64.ofNat (amount q s)).toNat = s.sent.toNat + amount q s ∧
    s.sent.toNat + amount q s ≤ q.crypto.length := by
  have lim : amount q s ≤ q.crypto.length - s.sent.toNat := Nat.min_le_left _ _
  have := q.cryptoBound
  simp [UInt64.toNat_add]
  omega

theorem Within.crypto (h : Within q start offset s) :
    Within q start offset (FramesOut.crypto q s) := by
  unfold FramesOut.crypto
  split
  · next ok =>
    obtain ⟨advance,limit⟩ := sentAdvance q s h.available
    refine ⟨?_,(StreamOut.gateStep (g := s.app.gate) ok.2.1).2,h.sent,h.credit,?_,?_⟩
    · change q.start + (s.app.wire ++ cryptoBytes q s ok.1).length ≤ 1184
      rw [List.length_append]
      have a := cryptoSize q s ok.1
      have b : amount q s ≤ s.room q - 11 := Nat.min_le_right _ _
      have c := ok.2.2
      unfold State.room at b c
      omega
    · exact Nat.le_trans h.monotone (advance.symm ▸ Nat.le_add_right _ _)
    · exact advance.symm ▸ limit
  · exact h

theorem Within.application (h : Within q start offset s) :
    Within q start offset (FramesOut.application q s) := by
  unfold FramesOut.application
  split
  · let t := AppFrames.reference (appInput q s) q.entries s.app.flags s.app.pending
      s.app.connSent s.app.gate s.app.packet
    have a : AppFrames.Within (appInput q s) s.app.connSent t :=
      AppFrames.accounting _ _ _ _ _ _ _ h.count
    refine ⟨?_,a.count,Nat.le_trans h.sent a.sent,?_,h.monotone,h.available⟩
    · change q.start + (s.app.wire ++ t.wire).length ≤ 1184
      rw [List.length_append]
      have b : t.wire.length ≤ 1184 - (q.start + s.app.wire.length) := a.room
      have := h.room
      omega
    · change t.connSent ≤ max start q.application.connMax
      have b : t.connSent ≤ max s.app.connSent q.application.connMax := a.credit
      have := h.credit
      omega
  · exact h

theorem Within.ping (h : Within q start offset s) :
    Within q start offset (FramesOut.ping q s) := by
  unfold FramesOut.ping
  split
  · exact ⟨h.room,h.count,h.sent,h.credit,h.monotone,h.available⟩
  · split
    · next ok =>
      refine ⟨?_,h.count,h.sent,h.credit,h.monotone,h.available⟩
      change q.start + (s.app.wire ++ [1]).length ≤ 1184
      rw [List.length_append,List.length_cons,List.length_nil]
      have := ok.2.1
      unfold State.room at this
      omega
    · exact h

theorem accounting (h : Valid q s) : Within q s.app.connSent s.sent.toNat (reference q s) := by
  unfold reference
  split
  · exact h.initial.closing
  · exact h.ack.crypto.application.ping

end Quic.FramesOut
