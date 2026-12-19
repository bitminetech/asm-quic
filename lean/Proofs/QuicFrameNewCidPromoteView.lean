import Proofs.QuicFrameNewCidInstallView

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


theorem move_step (g : Geometry p b) (i : Nat) (limit : i ≤ 48)
    (eq : view m b.state = place (view orig b.state) (b.conn+104)
      (segment (view orig b.state) (b.conn+160) i)) :
    view (moveWord b m i) b.state = place (view orig b.state) (b.conn+104)
      (segment (view orig b.state) (b.conn+160) (i+8)) := by
  have read : slotWord b m (160+i) = readLE (view orig b.state) (b.conn+160+i) 8 := by
    unfold slotWord
    rw [eq]
    apply readLE_agree
    intro j hj
    rw [place_out _ _ _ _ (.inr (by rw [segment_length];omega)),Nat.add_assoc b.conn 160 i]
  unfold moveWord
  rw [saveWord_view g _ _ (by omega) (slot_bound _ _ _),eq,read,place_word,octets_read,
    segment_append _ _ i 8,place_append,segment_length,Nat.add_assoc b.conn 104 i]

theorem promote_view (g : Geometry p b) :
    view (promote b m) b.state = place (view m b.state) (b.conn+104)
      (segment (view m b.state) (b.conn+160) 56) := by
  have start : view m b.state = place (view m b.state) (b.conn+104)
      (segment (view m b.state) (b.conn+160) 0) := by
    funext i
    rw [place_out _ _ _ _ (by rw [segment_length]; omega)]
  have a := move_step g 0 (by decide) start
  have c := move_step g 8 (by decide) a
  have d := move_step g 16 (by decide) c
  have e := move_step g 24 (by decide) d
  have f := move_step g 32 (by decide) e
  have h := move_step g 40 (by decide) f
  exact move_step g 48 (by decide) h

theorem marked_view (g : Geometry p b) :
    view (marked b m) b.state = activate (view m b.state) b.conn :=
  saveWord_view g _ _ (by decide) (Nat.or_lt_two_pow (slot_bound b m 72) (by decide))

theorem cleared_view (g : Geometry p b) :
    view (cleared b m) b.state = putWord (view m b.state) (b.conn+192) absent :=
  saveWord_view g _ _ (by decide) (show absent < 2^64 by unfold absent; decide)

theorem activate_spare (m : Bytes) (a : Nat) :
    segment (activate m a) (a+160) 56 = segment m (a+160) 56 := by
  unfold activate flags
  apply List.ext_getElem
  · simp
  intro i _ _
  simp only [segment,List.getElem_ofFn,putWord,Write.apply,if_neg
    (show ¬(a+72 ≤ a+160+i ∧ a+160+i < a+72+8) by omega)]

theorem activate_place (m : Bytes) (a d : Nat) (xs : List UInt8) (hd : a+80 ≤ d) :
    place (activate m a) d xs = activate (place m d xs) a := by
  have read : readLE (place m d xs) (a+72) 8 = readLE m (a+72) 8 := by
    apply readLE_agree
    intro j hj
    rw [place_out _ _ _ _ (.inl (by omega))]
  unfold activate flags
  rw [read,place_word,place_word]
  exact place_comm _ _ _ _ _ (.inl (by rw [octets_length];omega))

end Quic.FrameNewCid.Registered
