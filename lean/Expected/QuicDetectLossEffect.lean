import Expected.QuicDetectLossBatch
import Expected.QuicDetectLossLayout
import Reference.QuicCCLost

namespace Quic.DetectLoss.Registered

open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)
open Quic.RecordGone (Same putWord)

def connectionOffset (request : Bytes) := (readWord request 0).toNat
def timerOffset (conn : Nat) (input : Expected.Input) :=
  conn + RecordGone.spaceOffset input.space + 56

def deadline (input : Expected.Input) (i : Nat) :=
  encodeLossTime (prefixResult input i).lossTime

/-- A reference transition for each occupied record, in original ring order.
    A loss invokes the retirement reference with the loss flag. All other
    slots leave only the running minimum deadline in the state. -/
inductive Progress (size conn : Nat) (input : Expected.Input) (initial : Bytes) :
    Nat → Bytes → Prop where
  | reset {m} (effect : Same size m (putWord initial (timerOffset conn input) timerNone)) :
      Progress size conn input initial 0 m
  | keep {i m slot out} (prior : Progress size conn input initial i m)
      (atIndex : input.occupied[i]? = some slot)
      (kept : retireSlot input slot = false)
      (effect : Same size out (putWord m (timerOffset conn input) (deadline input (i+1)))) :
      Progress size conn input initial (i+1) out
  | remove {i m slot arg out} (prior : Progress size conn input initial i m)
      (atIndex : input.occupied[i]? = some slot)
      (lost : retireSlot input slot = true)
      (arguments : RecordGone.request arg = ⟨conn,slot.offset,false⟩)
      (effect : RecordGone.Result size m arg out) :
      Progress size conn input initial (i+1) out

def congestion (m : Bytes) (c : Nat) : CCLost.CongestionState :=
  ⟨readWord m (c+2248),readWord m (c+2232),readWord m (c+2240)⟩

def recovery (m : Bytes) (c : Nat) : PersistentCongestion.RecoveryState :=
  ⟨readWord m (c+2288),readWord m (c+2272),readWord m (c+2280),
    readWord m (c+2096),readWord m (c+2256),readWord m (c+2264),
    readWord m (c+2248),readWord m (c+2232),readWord m (c+2240)⟩

def lastLoss (input : Expected.Input) := latestInFlightLoss (scanResult input).lost
def span (input : Expected.Input) :=
  persistentCongestionSpan input.firstRTT input.history (scanResult input).lost

def unchangedExcept (size : Nat) (m out : Bytes) (words : List Nat) :=
  ∀ i < size, (∀ j ∈ words, i < j ∨ j+8 ≤ i) → out i = m i

def CongestionEffect (size c : Nat) (input : Expected.Input) (m out : Bytes) :=
  if lastLoss input = 0 then Same size out m
  else
    congestion out c = CCLost.transition (congestion m c)
        (BitVec.ofNat 64 (lastLoss input)) (BitVec.ofNat 64 input.now) ∧
    unchangedExcept size m out [c+2232,c+2240,c+2248]

def PersistentEffect (size c : Nat) (input : Expected.Input) (m out : Bytes) :=
  if span input = 0 then Same size out m
  else
    recovery out c = PersistentCongestion.transition (recovery m c) (BitVec.ofNat 64 (span input)) ∧
    unchangedExcept size m out [c+2232,c+2248,c+2264]

def status (input : Expected.Input) : BitVec 64 := if input.space ≤ 2 then 0 else 2

/-- The no-ACK case clears just the selected timer. An invalid space leaves
    the entire state untouched. No operation changes the occupied count. -/
def Effect (size conn : Nat) (input : Expected.Input) (initial out : Bytes) : Prop :=
  if input.space ≤ 2 then
    if input.largestAcked = none then
      Same size out (putWord initial (timerOffset conn input) timerNone)
    else
      ∃ scanned reduced, Progress size conn input initial input.occupied.length scanned ∧
        CongestionEffect size conn input scanned reduced ∧
        PersistentEffect size conn input reduced out ∧
        (readWord out (timerOffset conn input)).toNat = encodeLossTime (scanResult input).lossTime
  else Same size out initial

end Quic.DetectLoss.Registered
