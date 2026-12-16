import Proofs.QuicDetectLossEligibility
import Proofs.QuicDetectLossTiming

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem : Bytes} {item : Expected.Slot} {i : Nat} {pkt : Packet} {ack : Nat}

theorem Input.clockValues (a : Input mem p) (valid : a.x.space ≤ 2) :
    (clockW a.x).toNat = a.x.now ∧ (latestW a.x).toNat = a.x.latestRTT ∧
    (smoothW a.x).toNat = a.x.smoothedRTT := by
  have data := a.data valid
  unfold clockW latestW smoothW
  rw [← data.now,← data.latest,← data.smooth]
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]

theorem Input.lossDecision (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt)
    (someAck : a.x.largestAcked = some ack) (selected : eligible a.x.space ack pkt = true) :
    clearSlot a.x pkt = decide
      (3 ≤ (ackNumber (stateBytes mem p) a.c a.x - packetNumberW a item).toNat ∨
        cutoffW a.x ≠ unset ∧ (packetTimeW a item).toNat ≤ (cutoffW a.x).toNat) := by
  obtain ⟨now,latest,smooth⟩ := a.clockValues valid
  have high := a.ackValue valid someAck
  obtain ⟨_,key,stamp⟩ := a.packetValues valid atSlot live
  have finite : (clockW a.x).toNat < timerNone := by rw [now];exact (a.data valid).finite
  have le : pkt.number ≤ ack := by simpa [eligible] using (Bool.and_eq_true_iff.mp selected).2
  have test := word_lost_correct (clockW a.x) (latestW a.x) (smoothW a.x)
    (ackNumber (stateBytes mem p) a.c a.x) (packetNumberW a item) (packetTimeW a item)
    finite (by rw [key,high];exact le)
  rw [now,latest,smooth,high,key,stamp] at test
  rw [clearSlot,someAck]
  simp only [selected,Bool.true_and]
  exact test.symm

end Quic.DetectLoss.Registered
