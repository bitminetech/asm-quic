namespace Quic.DetectLoss

/-- Sent-packet properties used by RFC 9002 Appendix A.10. -/
structure Packet where
  space : Nat
  number : Nat
  timeSent : Nat
  inFlight : Bool
  ackEliciting : Bool
  deriving DecidableEq, Repr

structure Result where
  lost : List Packet
  lossTime : Option Nat
  deriving DecidableEq, Repr

def kPacketThreshold : Nat := 3

def kGranularity : Nat := 1000

/-- RFC 9002 §6.1.2, using integer microseconds and unbounded arithmetic. -/
def lossDelay (latestRTT smoothedRTT : Nat) : Nat :=
  max kGranularity (9 * max latestRTT smoothedRTT / 8)

def eligible (space largestAcked : Nat) (packet : Packet) : Bool :=
  packet.space == space && decide (packet.number ≤ largestAcked)

/-- Add the delay in the mathematical clock domain, including when now < delay. -/
def isLost (now delay largestAcked : Nat) (packet : Packet) : Bool :=
  decide (packet.timeSent + delay ≤ now ∨ packet.number + kPacketThreshold ≤ largestAcked)

def earliest (left : Option Nat) (right : Nat) : Option Nat :=
  some (match left with
    | none => right
    | some deadline => min deadline right)

/-- RFC 9002 Appendix A.10. The input list consists of unacknowledged packets. -/
def detectAndRemove (space now latestRTT smoothedRTT : Nat)
    (largestAcked : Option Nat) (unacknowledged : List Packet) : Result :=
  match largestAcked with
  | none => ⟨[], none⟩
  | some largest =>
    let delay := lossDelay latestRTT smoothedRTT
    let considered := unacknowledged.filter (eligible space largest)
    let lost := considered.filter (isLost now delay largest)
    let pending := considered.filter (fun p => !(isLost now delay largest p))
    ⟨lost, pending.foldl (fun acc p => earliest acc (p.timeSent + delay)) none⟩

/-- The finite timer ABI reserves the maximal word for a timer that cannot fire. -/
def timerNone : Nat := 2^64 - 1

def encodeLossTime (deadline : Option Nat) : Nat :=
  match deadline with
  | none => timerNone
  | some time => min time timerNone

/-- RFC 9002 Appendix B.8's aggregate timestamp for congestion accounting. -/
def latestInFlightLoss (lost : List Packet) : Nat :=
  lost.foldl (fun acc p => if p.inFlight then max acc p.timeSent else acc) 0

structure HistoryEntry where
  space : Nat
  number : Nat
  timeSent : Nat
  acknowledged : Bool
  deriving DecidableEq, Repr

/-- An acknowledgement at an endpoint's send time leaves the open interval clear. -/
def hasInteriorAck (history : List HistoryEntry) (low high : Nat) : Bool :=
  history.any fun p => p.acknowledged && decide (low < p.timeSent ∧ p.timeSent < high)

/-- RFC 9002 §7.6.2 and Appendix B.8. Check every pair of newly lost endpoints. -/
def persistentCongestionSpan (firstRTT : Option Nat) (history : List HistoryEntry)
    (lost : List Packet) : Nat :=
  match firstRTT with
  | none => 0
  | some first =>
    let endpoints := lost.filter fun p => p.ackEliciting && decide (first < p.timeSent)
    endpoints.foldl (fun batchMax high =>
      endpoints.foldl (fun pairMax low =>
        if hasInteriorAck history low.timeSent high.timeSent then pairMax
        else max pairMax (high.timeSent - low.timeSent)) batchMax) 0

end Quic.DetectLoss
