import Proofs.QuicDetectLossDeadlineRule
import Proofs.QuicDetectLossScanState
import Proofs.QuicRecordGoneBits

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem : Bytes} {item : Expected.Slot} {i : Nat} {pkt : Packet}

def flagsW (a : Input mem p) (item : Expected.Slot) := infoW a item >>> (24 : Nat)

theorem Input.packetFlags (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt) :
    (flagsW a item &&& 4 != 0) = pkt.inFlight ∧
    (flagsW a item &&& 2 != 0) = pkt.ackEliciting := by
  have data := ((a.occupied valid atSlot).slots atSlot).2
  unfold slotData at data
  rw [live] at data
  obtain ⟨_,_,_,_,_,flight,eliciting,_⟩ := data
  let m := stateBytes mem p
  let r : RecordGone.Request := ⟨a.c,item.offset,false⟩
  rw [flight,eliciting]
  have word : (infoW a item).toNat = RecordGone.info m r := RecordGone.Registered.metadata_nat m r
  change _ = RecordGone.flag (infoW a item).toNat 2 ∧ _ = RecordGone.flag (infoW a item).toNat 1
  rw [word]
  exact ⟨RecordGone.Registered.inFlight_shift m r,RecordGone.Registered.eliciting_shift m r⟩

theorem Input.latestBound (a : Input mem p) (valid : a.x.space ≤ 2)
    (le : i ≤ a.x.occupied.length) : latestInFlightLoss (prefixResult a.x i).lost < 2^64 := by
  induction i with
  | zero => rw [(prefix_zero _).1];exact Nat.zero_lt_succ _
  | succ i ih =>
    have prior := ih (by omega)
    have index : i < a.x.occupied.length := by omega
    have atSlot : a.x.occupied[i]? = some a.x.occupied[i] := List.getElem?_eq_getElem (by omega)
    by_cases gone : ∃ pkt, a.x.occupied[i].live = some pkt ∧ clearSlot a.x pkt = true
    · obtain ⟨pkt,live,lost⟩ := gone
      have fits := (a.packetValues valid atSlot live).2.2
      have bound : pkt.timeSent < 2^64 := fits ▸ (packetTimeW a a.x.occupied[i]).isLt
      rw [(prefix_lost a.x i _ _ atSlot live lost).2.2.1]
      split <;> omega
    · have kept (pkt : Packet) (live : a.x.occupied[i].live = some pkt) : clearSlot a.x pkt = false :=
        Bool.eq_false_iff.mpr (fun h => gone ⟨pkt,live,h⟩)
      rw [(prefix_no_loss a.x i _ atSlot kept).1];exact prior

theorem Input.advanceLatest (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt)
    (lost : clearSlot a.x pkt = true) :
    latestLossW a.x (i+1) = if pkt.inFlight then
      wordMaximum (packetTimeW a item) (latestLossW a.x i) else latestLossW a.x i := by
  have fits := a.latestBound (i := i) valid (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atSlot).1)
  have sent := (a.packetValues valid atSlot live).2.2
  have stamp : BitVec.ofNat 64 pkt.timeSent = packetTimeW a item := by
    rw [← sent,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  unfold latestLossW
  rw [(prefix_lost a.x i item pkt atSlot live lost).2.2.1]
  split
  · unfold wordMaximum
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,sent]
    split
    · next lt => rw [Nat.max_eq_right (Nat.le_of_lt lt),stamp]
    · next ge => rw [Nat.max_eq_left (Nat.le_of_not_gt ge)]
  · rfl

end Quic.DetectLoss.Registered
