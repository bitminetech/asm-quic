import Proofs.QuicDetectLossFields
import Proofs.QuicRecordGoneAccounting

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

def cleared (m : Bytes) (c : Nat) (x : Expected.Input) :=
  StreamLost.writeWord m (timerOffset c x) (-1)
def ackOffset (c : Nat) (x : Expected.Input) := c + RecordGone.spaceOffset x.space + 16
def ackNumber (m : Bytes) (c : Nat) (x : Expected.Input) := readWord m (ackOffset c x)

theorem cleared_effect (m : Bytes) (c : Nat) (x : Expected.Input) :
    cleared m c x = RecordGone.putWord m (timerOffset c x) timerNone :=
  RecordGone.Registered.sameWrite _ _ (-1)

theorem cleared_number (m : Bytes) (c : Nat) (x : Expected.Input) :
    readWord (cleared m c x) (ackOffset c x) = ackNumber m c x := by
  apply BitVec.eq_of_toNat_eq
  rw [ackNumber,StreamAdvance.wordNat,StreamAdvance.wordNat]
  apply StreamDropRx.readLE_agree
  intro i hi
  unfold cleared StreamLost.writeWord timerOffset ackOffset
  rw [if_neg (by omega)]

variable {p : Buffers} {mem : Bytes}
theorem Input.no_ack (h : Input mem p) (valid : h.x.space ≤ 2) :
    ackNumber (stateBytes mem p) h.c h.x = -1 ↔ h.x.largestAcked = none := by
  let v := ackNumber (stateBytes mem p) h.c h.x
  have eq : optional v = h.x.largestAcked := (h.data valid).largest
  change v = -1 ↔ _
  rw [← eq, optional]
  have test : v = -1 ↔ v.toNat = timerNone :=
    ⟨fun hv => by rw [hv];rfl,fun hv => BitVec.eq_of_toNat_eq hv⟩
  rw [test]
  split
  · exact iff_of_true (by assumption) rfl
  · exact iff_of_false (by assumption) (by simp)

theorem cleared_post {out : Bytes} (h : Input mem p) (valid : h.x.space ≤ 2)
    (noAck : h.x.largestAcked = none)
    (w : View p out (cleared (stateBytes mem p) h.c h.x)) :
    Effect p.extent h.c h.x (stateBytes mem p) out := by
  rw [Effect,if_pos valid,if_pos noAck,← cleared_effect]
  exact w

end Quic.DetectLoss.Registered
