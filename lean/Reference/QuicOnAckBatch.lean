import Reference.QuicOnAck
import Reference.QuicRingTidy
import Reference.QuicSetLossTimerRFC9002

namespace Quic.OnAck

/-- History includes retired eliciting packets. Only positive non-eliciting
evidence can add a send time to the live packet collection. -/
structure Retained where
  row : DetectLoss.HistoryEntry
  nonEliciting : Bool
  deriving DecidableEq, Repr

def Retained.receipt (h : Retained) : SentPacket :=
  ⟨⟨h.row.space,h.row.number,h.row.timeSent,false,false⟩,0⟩

def Retained.visible (h : Retained) (ack : Ack) (live : List SentPacket) : Bool :=
  h.nonEliciting && !h.row.acknowledged && ack.covers h.row.space h.row.number &&
    !live.any fun s => s.packet.space == h.row.space && s.packet.number == h.row.number

/-- A history-only receipt is accounted for by marking the row. It has no
flight bytes or references. Uncovered rows stay in history and never enter
the live packet loss scan. -/
def withReceipts (before : State) (ack : Ack) (history : List Retained) : State :=
  { before with
    sent := before.sent ++ ((history.filter (·.visible ack before.sent)).map Retained.receipt)
    history := history.map Retained.row }

def process (before : State) (now : Nat) (ack : Ack) (history : List Retained) : Result :=
  reference (withReceipts before ack history) now ack

def scheduled (after : State) (phase flags received transmitted now : Word)
    (last : Nat → Word) : Word :=
  let encode := fun n : Option Nat => BitVec.ofNat 64 (n.getD DetectLoss.timerNone)
  let space := fun s : SetLossTimer.Space =>
    let i := s.id.toNat
    SetLossTimer.SpaceRecovery.mk (BitVec.ofNat 64 (DetectLoss.encodeLossTime (after.lossTime i)))
      (BitVec.ofNat 64 (after.ackElicitingInFlight i)) (last i)
  let recovery : SetLossTimer.Recovery :=
    ⟨space,phase,if after.isServer then 1 else 0,flags,now,after.rtt.smoothed,
      after.rtt.variance,after.maxAckDelay,BitVec.ofNat 64 after.ptoCount⟩
  SetLossTimer.RFC9002.choose ⟨recovery,received,transmitted,encode (after.largestAcked 1)⟩

end Quic.OnAck
