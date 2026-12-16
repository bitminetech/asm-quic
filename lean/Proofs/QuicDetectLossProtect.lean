import Expected.QuicDetectLossStorage
import Proofs.QuicDetectLossTiming
import Proofs.QuicRecordGoneProtect
import Proofs.QuicRecordGoneReference

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

open Quic.RecordGone.Registered (FrameData get_frame)
open Quic.RefLost.Registered (query lookup_path action_route perform)
open Quic.RefAcked (lookup)
open Quic.StreamLost (writeWord)

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

/-- Bytes needed after a retirement. The selected timer is also protected
    during retirement. The scan itself writes it when a deadline decreases. -/
def Retained (c heap timer i : Nat) :=
  i < c+72 ∨ (c+2192 ≤ i ∧ i < c+2224) ∨ (c+2256 ≤ i ∧ i < c+2296) ∨
    (timer ≤ i ∧ i < timer+8) ∨ (heap ≤ i ∧ c+2520 ≤ i)

theorem disjoint_space (space other : Nat) (field : Nat) (whereAt : field = 384 ∨ field = 488) :
    RecordGone.spaceOffset space + 56 + 8 ≤ RecordGone.spaceOffset other + field ∨
    RecordGone.spaceOffset other + field + 8 ≤ RecordGone.spaceOffset space + 56 := by
  unfold RecordGone.spaceOffset Quic.Space.offset
  repeat' split
  all_goals simp only [Space.PacketNumberSpace.index] <;> omega

theorem space_end (space : Nat) : RecordGone.spaceOffset space + 496 ≤ 1832 := by
  unfold RecordGone.spaceOffset Quic.Space.offset
  repeat' split
  all_goals simp only [Space.PacketNumberSpace.index] <;> omega

theorem Retained.apart {c heap i} {x : Expected.Input}
    (keep : Retained c heap (timerOffset c x) i) (space field : Nat)
    (atField : field = 384 ∨ field = 488) :
    i < c + RecordGone.spaceOffset space + field ∨
      c + RecordGone.spaceOffset space + field + 8 ≤ i := by
  have sep := disjoint_space x.space space field atField
  have hi := space_end space
  unfold Retained timerOffset at keep
  omega

theorem word_keep (m : Bytes) (off i : Nat) (v : Address)
    (sep : i < off ∨ off+8 ≤ i) : writeWord m off v i = m i := by
  rw [writeWord,if_neg (by omega)]

theorem stream_keep (m : Bytes) (s : StreamLost.State) (q : StreamLost.Request)
    (b i : Nat) (sep : i < b ∨ b+352 ≤ i) : StreamLost.update m b s q i = m i := by
  have marked : StreamLost.mark m b s q i = m i := by
    unfold StreamLost.mark
    split
    · exact word_keep _ _ _ _ (by omega)
    rfl
  unfold StreamLost.update
  split
  · have sound := RangesAdd.plan_sound (RangesAdd.active m (b+128)) (StreamLost.lostRange s q)
    generalize RangesAdd.plan _ _ = result at sound ⊢
    obtain ⟨status, splice⟩ := result
    cases splice with
    | none => exact marked
    | some op =>
      simp only [RangesAdd.PlanResultValid,RangesAdd.active_length] at sound
      refine Eq.trans (RangesAdd.splice_preserves_outside op _ _ _ _ _ sound.2.1
        sound.2.2.2.2.2 sound.2.2.2.2.1 ?_) marked
      change i < b+128 ∨ b+128+(8+16*4) ≤ i
      omega
  exact marked

variable {m : Bytes} {f : RecordGone.FrameCall} {b : RecordGone.Registered.Buffers}

theorem selection (d : FrameData b m f) (live : lookup m f.lost.ref.toNat ≠ 0) :
    f.connection + 2520 ≤ (lookup m f.lost.ref.toNat).toNat ∧
    (lookup m f.lost.ref.toNat).toNat + 352 ≤ d.layout.heapOffset := by
  refine ⟨?_,RecordGone.Registered.table_before d live⟩
  let x := query m f.lost.ref
  have value : lookup m f.lost.ref.toNat = if x.path = .live then x.slotOffset else 0 :=
    lookup_path _ _
  have selected : x.path = .live := by
    apply Decidable.byContradiction
    intro bad
    rw [value,if_neg bad] at live
    exact live rfl
  have index : x.index.toNat < x.count.toNat := by
    apply Decidable.byContradiction
    intro bad
    simp [RefStream.Registered.Input.path,RefStream.path,bad] at selected
  have off : x.slotOffset.toNat = (readWord m 928).toNat + x.index.toNat*352 :=
    (RefStream.selected_fits d.layout x.index index).1
  rw [value,if_pos selected,off,d.layout.tablePosition,d.connection]
  have bound := d.index
  unfold StreamAt.tableOffset ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride
  omega

theorem callback_keep (d : FrameData b m f) {c heap i : Nat} {x : Expected.Input}
    (cn : f.connection = c) (fits : c < 2^64) (start : d.layout.heapOffset = heap)
    (keep : Retained c heap (timerOffset c x) i) :
    RefLost.update m f.lost i = m i := by
  have conn : f.lost.conn.toNat = c := by
    rw [RecordGone.FrameCall.lost,cn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  have limits := timer_bounds c x
  have which := keep
  unfold Retained at which
  unfold RefLost.update
  rw [action_route]
  cases RefLost.Registered.route (m f.lost.ref.toNat) with
  | ignore => rfl
  | retire => exact word_keep _ _ _ _ (by omega)
  | advertise mask => exact word_keep _ _ _ _ (by omega)
  | crypto =>
    simp only [perform]
    split
    · rfl
    apply word_keep
    rw [RefLost.Request.spaceBase,conn]
    exact keep.apart _ _ (.inl rfl)
  | lookup mask =>
    simp only [perform]
    split
    · rfl
    next live =>
      obtain ⟨lo,hi⟩ := selection d live
      have sep : i < (lookup m f.lost.ref.toNat).toNat ∨ (lookup m f.lost.ref.toNat).toNat + 352 ≤ i := by omega
      split
      · exact stream_keep _ _ _ _ _ sep
      exact word_keep _ _ _ _ (by omega)

end Quic.DetectLoss.Registered
