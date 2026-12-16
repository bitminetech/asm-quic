import Expected.QuicRecordGoneResident
import Proofs.QuicRecordGoneRecords
import Proofs.QuicRefLostAction
import Proofs.QuicRefLostCrypto
import Proofs.QuicRefLostLookup
import Proofs.QuicRangesAddReference

namespace Quic.RecordGone.Registered

open Quic.Baseline (Address)
open Quic.RefLost.Registered (query lookup_path action_route perform)
open Quic.RefAcked (lookup)
open Quic.RangesAdd (readWord)
open Quic.StreamLost (writeWord)
set_option maxHeartbeats 2900000
set_option maxRecDepth 20000

variable {m : Bytes} {f : FrameCall} {p : Buffers} {r : Request}

theorem word_earlier (m : Bytes) (off i : Nat) (v : Address) (fit : off+8 ≤ i) :
    writeWord m off v i = m i := by
  rw [writeWord,if_neg (by omega)]

theorem loss_stream (m : Bytes) (s : StreamLost.State) (q : StreamLost.Request)
    (b i : Nat) (fit : b+352 ≤ i) : StreamLost.update m b s q i = m i := by
  have marked : StreamLost.mark m b s q i = m i := by
    unfold StreamLost.mark
    split
    · exact word_earlier _ _ _ _ (by omega)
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
        sound.2.2.2.2.2 sound.2.2.2.2.1 (.inr ?_)) marked
      change b+128+(8+16*4) ≤ i
      omega
  exact marked

theorem table_before (d : FrameData p m f)
    (address : (lookup m f.lost.ref.toNat) ≠ 0) :
    (lookup m f.lost.ref.toNat).toNat + 352 ≤ d.layout.heapOffset := by
  let x := query m f.lost.ref
  have value : lookup m f.lost.ref.toNat = if x.path = .live then x.slotOffset else 0 :=
    lookup_path _ _
  have live : x.path = .live := by
    apply Decidable.byContradiction
    intro bad
    rw [value,if_neg bad] at address
    exact address rfl
  have index : x.index.toNat < x.count.toNat := by
    apply Decidable.byContradiction
    intro bad
    simp [RefStream.Registered.Input.path,RefStream.path,bad] at live
  have selected : x.slotOffset.toNat = (readWord m 928).toNat + x.index.toNat*352 :=
    (RefStream.selected_fits d.layout x.index index).1
  have upper : (readWord m 928).toNat + x.count.toNat*352 ≤ d.layout.heapOffset :=
    d.layout.tableExtent
  rw [value,if_pos live,selected]
  omega

theorem loss_before (d : FrameData p m f) (r : Request) (cn : f.connection = r.connection)
    (ring : d.layout.heapOffset ≤ r.record) :
    RefLost.update m f.lost (r.record+18) = m (r.record+18) := by
  have room : r.connection+2520 ≤ d.layout.heapOffset := by
    have limit := d.layout.tableExtent
    have idx := d.index
    have pos := d.layout.tablePosition
    have eq := d.connection
    unfold ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride at eq
    unfold StreamAt.tableOffset at pos
    omega
  have conn : f.lost.conn.toNat ≤ r.connection := by
    rw [FrameCall.lost,cn]
    exact Nat.mod_le _ _
  unfold RefLost.update
  rw [action_route]
  cases RefLost.Registered.route (m f.lost.ref.toNat) with
  | ignore => rfl
  | retire => exact word_earlier _ _ _ _ (by omega)
  | advertise mask => exact word_earlier _ _ _ _ (by omega)
  | crypto =>
    have fit := (RefLost.Registered.crypto_bounds f.lost.space.toNat).1
    have enough : f.lost.spaceBase+384+8 ≤ r.record+18 := by
      unfold RefLost.Request.spaceBase;omega
    simp only [perform]
    split
    · rfl
    exact word_earlier _ _ _ _ enough
  | lookup mask =>
    simp only [perform]
    split
    · rfl
    next nonzero =>
      have fit := table_before d nonzero
      split
      · exact loss_stream _ _ _ _ _ (by omega)
      exact word_earlier _ _ _ _ (by omega)

theorem get_frame (m : Bytes) (r : Request) {i : Nat} {f : FrameCall}
    (atIndex : (frameCalls m r)[i]? = some f) : ExpectedFrameAt m r i f := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  rw [← eq]
  exact calls_in_order _ _ _ lt

theorem loss_space {mem : Bytes} (d : Input mem p) (ring : Resident d)
    (mode : (request (requestBytes mem p)).acknowledged = false)
    {i : Nat} {retired : List Nat}
    (prev : Progress p.extent (stateBytes mem p) (requestBytes mem p) i retired m) :
    let r := request (requestBytes mem p)
    (m (r.record+18)).toNat = packetSpace (info (stateBytes mem p) r) := by
  let r := request (requestBytes mem p)
  have bound : r.record+128 ≤ p.extent := d.valid.2.2.2.2.2.2.2.1.2
  have fit : r.record+18 < p.extent := by omega
  induction prev with
  | start ok =>
    exact (congrArg UInt8.toNat (ok _ fit)).trans (byte_space d.valid)
  | @advance i old m f freed out prev atIndex step ih =>
    have facts := get_frame _ _ atIndex
    cases step with
    | loss _ effect =>
      have keep := loss_before (d.frame prev atIndex) r facts.1 (ring prev atIndex)
      exact (congrArg UInt8.toNat ((effect _ fit).trans keep)).trans ih
    | ack kind =>
      exact False.elim (Bool.noConfusion (kind.symm.trans (facts.2.2.2.trans mode)))

end Quic.RecordGone.Registered