import Reference.QuicAppFrames
import Proofs.QuicStreamOut

namespace Quic.AppFrames

variable {q : Request} {s : State} {start : Nat}

private theorem width (x : UInt64) (bound : x.toNat < 2^62) :
    (Vput.encode x bound).length ≤ 8 := by
  rw [Vput.encode_loopBytes,Vput.loopBytes_length]
  unfold Vput.widthClass
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem Control.fits (q : Request) (c : Control) : (c.encode q).length ≤ c.reserve := by
  have := width q.sequence q.seqBound
  have := width q.rxMax q.rxBound
  have := width q.peerMax q.peerBound
  cases c <;> simp [encode,reserve] <;> omega

theorem retire_sequence (q : Request) :
    (Control.retire.record q).offsetLength = q.sequence.toBitVec := by
  simp [Control.record,AddRef.pack]

theorem path_preserves_count (s : State) :
    (Control.response.gate s).referenceCount = s.gate.referenceCount := rfl

structure Within (q : Request) (start : Nat) (s : State) : Prop where
  room : s.wire.length ≤ q.room
  count : s.gate.referenceCount.toNat ≤ AddRef.capacity
  sent : start ≤ s.connSent
  credit : s.connSent ≤ max start q.connMax

theorem Within.control (h : Within q start s) (c : Control) :
    Within q start (AppFrames.control q s c) := by
  unfold AppFrames.control
  split
  · next ok =>
    refine ⟨?_,?_,h.sent,h.credit⟩
    · change (s.wire ++ c.encode q).length ≤ q.room
      rw [List.length_append]
      have bound := Nat.le_trans (c.fits q) ok.2.1
      unfold State.room at bound
      have := h.room
      omega
    · change (c.gate s).referenceCount.toNat ≤ AddRef.capacity
      by_cases resp : c = .response
      · subst c; exact h.count
      · simp only [Control.gate,resp,if_false]
        apply (StreamOut.gateStep (g := s.gate) _).2
        simpa only [Control.need,resp,if_false] using ok.2.2
  · exact h

theorem Within.controls (h : Within q start s) :
    Within q start (AppFrames.controls q s) :=
  ((((h.control .done).control .response).control .retire).control .data).control .streams

theorem Within.visit (h : Within q start s) (e : Entry) : Within q start (AppFrames.visit q s e) := by
  cases e with
  | unassigned => exact h
  | assigned st =>
    have a : StreamOut.Accounting (source q s st) (runStream q s st) :=
      StreamOut.accounting _ _ _ _ _ _ h.count
    obtain ⟨n,lim,_,charge⟩ := a.charged
    have bound : n ≤ q.connMax - s.connSent := Nat.le_trans lim (Nat.min_le_right _ _)
    change (runStream q s st).connSent = s.connSent + n at charge
    refine ⟨?_,a.slots,?_,?_⟩
    · change (s.wire ++ (runStream q s st).wire).length ≤ q.room
      rw [List.length_append]
      have fit : (runStream q s st).wire.length ≤ q.room - s.wire.length := a.room
      have := h.room
      omega
    · change start ≤ (runStream q s st).connSent
      have := h.sent
      omega
    · change (runStream q s st).connSent ≤ max start q.connMax
      have := h.credit
      omega

theorem Within.chain (h : Within q start s) (es : List Entry) :
    Within q start (es.foldl (AppFrames.visit q) s) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (h.visit e)

theorem accounting (q : Request) (es : List Entry) (flags : UInt64) (pending : Bool)
    (sent : Nat) (gate : MayElicit.Input) (packet : StreamOut.Packet)
    (slots : gate.referenceCount.toNat ≤ AddRef.capacity) :
    Within q sent (reference q es flags pending sent gate packet) := by
  have h : Within q sent (initial flags pending sent gate packet) :=
    ⟨Nat.zero_le _,slots,Nat.le_refl _,Nat.le_max_left _ _⟩
  exact h.controls.chain es

end Quic.AppFrames
