import Reference.QuicRingFree

namespace Quic.MayElicit

structure Input where
  sentCount : UInt64
  sentCapacity : UInt64
  inFlight : UInt64
  congestionWindow : UInt64
  packetFlags : UInt64
  referenceCount : UInt64
  spaceFlags : UInt64
  needsReference : UInt64
  deriving Repr, DecidableEq

/-- Admission under local record and frame-reference bounds and the RFC 9002
    congestion rules. Only the first eliciting frame reserves window room. -/
def allowed (input : Input) : Bool :=
  Quic.RingFree.available input.sentCount input.sentCapacity == 1 &&
  (input.needsReference == 0 || decide (input.referenceCount.toNat < 6)) &&
  ((input.packetFlags &&& 2) != 0 ||
   (input.spaceFlags &&& 8) != 0 ||
   decide (input.inFlight.toNat + 1200 ≤ input.congestionWindow.toNat))

def decisionWord (input : Input) : UInt64 :=
  if allowed input then 1 else 0

end Quic.MayElicit
