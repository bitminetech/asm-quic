import Proofs.QuicDetectLossSummary
import Proofs.QuicDetectLossFirstSample
import Proofs.QuicDetectLossScanState

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

set_option maxHeartbeats 700000
set_option maxRecDepth 16000

variable {p : Buffers} {mem m : Bytes} {n : Nat}

def lossWord (x : Expected.Input) := BitVec.ofNat 64 (lastLoss x)
def spanWord (x : Expected.Input) := BitVec.ofNat 64 (span x)

theorem Input.packetTimes (a : Input mem p) (valid : a.x.space ≤ 2) :
    ∀ pkt ∈ a.x.occupied.filterMap Expected.Slot.live, pkt.timeSent < 2^64 := by
  intro pkt hp
  obtain ⟨item,hi,live⟩ := List.mem_filterMap.mp hp
  obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp hi
  rw [← (a.packetValues valid atSlot live).2.2]
  exact (packetTimeW a item).isLt

theorem Input.lossTimes (a : Input mem p) (valid : a.x.space ≤ 2) :
    ∀ pkt ∈ (scanResult a.x).lost, pkt.timeSent < 2^64 := by
  intro pkt hp
  unfold scanResult detectAndRemove at hp
  cases h : a.x.largestAcked with
  | none => simp [h] at hp
  | some largest =>
    rw [h] at hp
    exact a.packetTimes valid pkt (List.mem_filter.mp (List.mem_filter.mp hp).1).1

theorem Input.ackTimes (a : Input mem p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    ∀ row ∈ a.x.history, row.timeSent < 2^64 := by
  intro row member
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp member
  have data := ((a.data valid).nonempty ne).trailer.entries atRow
  rw [data.2.1]
  exact BitVec.isLt _

theorem Input.sampleFits (a : Input mem p) (valid : a.x.space ≤ 2) :
    ∀ t, a.x.firstRTT = some t → t < 2^64 := by
  intro t ht
  rw [← (a.data valid).first,optional] at ht
  split at ht
  · cases ht
  · rw [← Option.some.inj ht]
    exact BitVec.isLt _

private theorem latestFits (xs : List Packet) (times : ∀ pkt ∈ xs, pkt.timeSent < 2^64)
    (start : Nat) (fit : start < 2^64) :
    xs.foldl (fun acc p => if p.inFlight then max acc p.timeSent else acc) start < 2^64 := by
  induction xs generalizing start with
  | nil => exact fit
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih (fun p h => times p (List.mem_cons_of_mem _ h))
    have bound := times x List.mem_cons_self
    split
    · exact Nat.max_lt.mpr ⟨fit,bound⟩
    · exact fit

theorem Input.lossValue (a : Input mem p) (valid : a.x.space ≤ 2) :
    (lossWord a.x).toNat = lastLoss a.x :=
  Nat.mod_eq_of_lt (latestFits _ (a.lossTimes valid) 0 (by decide))

theorem Input.spanValue (a : Input mem p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ []) :
    (spanWord a.x).toNat = span a.x := by
  apply Nat.mod_eq_of_lt
  unfold span
  rw [batch_summary _ (a.sampleFits valid) (a.ackTimes valid ne) (a.lossTimes valid)]
  exact batch_span_fits _ _

theorem Input.maxSpan (a : Input mem p) (valid : a.x.space ≤ 2) :
    bestW (prefixCursor a.x a.x.occupied.length).2 = spanWord a.x := by
  unfold bestW
  rw [cursor_complete _ (a.data valid).history (a.data valid).ordered]
  rfl

theorem Progress.endTime {a : Input mem p}
    (h : Progress p.extent a.c a.x (stateBytes mem p) n m) (valid : a.x.space ≤ 2) :
    readWord m 208 = clockW a.x := by
  have hi := a.afterHeader
  rw [(Progress.stable (a := a) h valid).field valid _ (.inl (by omega)),
    clockW,← (a.data valid).now,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Progress.sampleAtEnd {a : Input mem p}
    (h : Progress p.extent a.c a.x (stateBytes mem p) n m) (valid : a.x.space ≤ 2) :
    readWord m (a.c+2288) = firstSample a.x.firstRTT := by
  have eq : optional (firstW a) = a.x.firstRTT := (a.data valid).first
  rw [Progress.firstSampleWord (a := a) h valid,← eq,optional]
  split
  · rename_i zero
    apply BitVec.eq_of_toNat_eq
    exact zero
  · simp [firstSample]

theorem Input.exactSpan (a : Input mem p) (valid : a.x.space ≤ 2) (ne : a.x.occupied ≠ [])
    (sample : readWord m (a.c+2288) = firstSample a.x.firstRTT) :
    PersistentCongestion.Linked.ExactSummary (recovery m a.c)
      (batch a.x.history (scanResult a.x).lost) (spanWord a.x) := by
  apply cursor_summary a.x (recovery m a.c) (spanWord a.x) sample (a.sampleFits valid) (a.ackTimes valid ne)
    (a.packetTimes valid) (a.data valid).history (a.data valid).ordered
  rw [a.spanValue valid ne,cursor_complete _ (a.data valid).history (a.data valid).ordered]
  rfl

end Quic.DetectLoss.Registered
