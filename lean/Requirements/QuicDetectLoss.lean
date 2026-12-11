import Reference.QuicDetectLoss

namespace Quic.DetectLoss

/-- The requirements use the original thresholds and do not depend on the assembly. -/
def ThresholdLoss (now latestRTT smoothedRTT largestAcked : Nat) (p : Packet) : Prop :=
  p.timeSent + max 1000 (9 * max latestRTT smoothedRTT / 8) ≤ now ∨
  p.number + 3 ≤ largestAcked

def NewlyLost (space now latestRTT smoothedRTT largestAcked : Nat)
    (unacknowledged : List Packet) (p : Packet) : Prop :=
  p ∈ unacknowledged ∧ p.space = space ∧ p.number ≤ largestAcked ∧
  ThresholdLoss now latestRTT smoothedRTT largestAcked p

def PendingDeadline (space now latestRTT smoothedRTT largestAcked : Nat)
    (unacknowledged : List Packet) (t : Nat) : Prop :=
  ∃ p ∈ unacknowledged, p.space = space ∧ p.number ≤ largestAcked ∧
    ¬ ThresholdLoss now latestRTT smoothedRTT largestAcked p ∧
    t = p.timeSent + max 1000 (9 * max latestRTT smoothedRTT / 8)

def EarliestDeadline (pending : Nat → Prop) (deadline : Option Nat) : Prop :=
  match deadline with
  | none => ∀ t, ¬ pending t
  | some t => pending t ∧ ∀ u, pending u → t ≤ u

end Quic.DetectLoss
