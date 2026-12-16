import Expected.QuicDetectLossContract

namespace Quic.DetectLoss

def prefixPackets (input : Expected.Input) (index : Nat) : List Packet :=
  (input.occupied.take index).filterMap Expected.Slot.live

def prefixResult (input : Expected.Input) (index : Nat) : Result :=
  detectAndRemove input.space input.now input.latestRTT input.smoothedRTT input.largestAcked
    (prefixPackets input index)

def clearSlot (input : Expected.Input) (packet : Packet) : Bool :=
  match input.largestAcked with
  | none => false
  | some largest =>
    eligible input.space largest packet &&
      isLost input.now (lossDelay input.latestRTT input.smoothedRTT) largest packet

/-- The result over the entry ring, before any live bit has been cleared. -/
def scanResult (input : Expected.Input) : Result :=
  detectAndRemove input.space input.now input.latestRTT input.smoothedRTT input.largestAcked
    (input.occupied.filterMap Expected.Slot.live)

def retireSlot (input : Expected.Input) (slot : Expected.Slot) : Bool :=
  slot.live.any (clearSlot input)

end Quic.DetectLoss
