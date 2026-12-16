import Proofs.QuicRecordGoneBits

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address)
open Quic.StreamLost (writeWord)
open Quic.RangesAdd (readWord)
set_option maxHeartbeats 2600000

theorem disjoint_record {m b : Bytes} {n : Nat} (valid : Entry m b n) :
    (request b).connection + 2520 ≤ (request b).record ∨
    (request b).record + 128 ≤ (request b).connection := by
  let r := request b
  let ring := readLE m (r.connection+2192) 8
  let capacity := readLE m (r.connection+2200) 8
  let head := readLE m (r.connection+2208) 8
  let count := readLE m (r.connection+2216) 8
  have apart : r.connection + 2520 ≤ ring ∨ ring + capacity * 128 ≤ r.connection :=
    valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have pos : 0 < capacity := valid.2.2.2.2.2.2.2.2.2.1
  obtain ⟨i,_,hi⟩ : ∃ i < count, r.record = ring + 128 * ((head+i)%capacity) :=
    valid.2.2.2.2.2.2.2.2.2.2.2.2.1
  change r.connection + 2520 ≤ r.record ∨ r.record + 128 ≤ r.connection
  have lt := Nat.mod_lt (head+i) pos
  omega

theorem prior_connection {m b : Bytes} {n : Nat} (valid : Entry m b n) {i : Nat}
    (lo : (request b).connection ≤ i) (hi : i+8 ≤ (request b).connection+2520) :
    readWord (cleared m (request b)) i = readWord m i := by
  have apart := disjoint_record valid
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  apply StreamDropRx.readLE_agree
  intro j hj
  unfold cleared writeWord
  rw [if_neg (by omega)]

theorem prior_flight {m b : Bytes} {n : Nat} (valid : Entry m b n) :
    readWord (cleared m (request b)) (flightOffset (request b)) = flightBytes m (request b) :=
  prior_connection valid (by unfold flightOffset;omega) (by unfold flightOffset;omega)

theorem space_offset (m : Bytes) (r : Request) :
    numberSpace m r = 344 ∨ numberSpace m r = 840 ∨ numberSpace m r = 1336 := by
  unfold numberSpace spaceOffset
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem prior_count {m b : Bytes} {n : Nat} (valid : Entry m b n) :
    readWord (afterFlight m (request b)) (elicitingOffset (request b) (info m (request b))) =
    countWord m (request b) := by
  let r := request b
  let i := r.connection + numberSpace m r + 488
  have off := space_offset m r
  have lo : r.connection ≤ i := by unfold i;omega
  have hi : i+8 ≤ r.connection+2224 := by unfold i;omega
  have old : readWord (cleared m r) i = readWord m i :=
    prior_connection valid lo (by change i+8 ≤ r.connection+2520;omega)
  change readWord (afterFlight m r) i = readWord m i
  refine Eq.trans ?_ old
  unfold afterFlight
  split
  · apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro j hj
    unfold writeWord flightOffset
    rw [if_neg (by omega)]
  rfl

def debited (m : Bytes) (r : Request) :=
  writeWord (cleared m r) (flightOffset r) (subtract (flightBytes m r) (packetBytes m r))

end Quic.RecordGone.Registered