import Reference.QuicDatagram

namespace Quic.Datagram

open Quic.HistoryReserve (History)

/-- Outstanding packet fields are reserved together while the history
descriptor remains shared with the per-connection flight ring. -/
def Reserved (history : History) (packets : List Packet) : Prop :=
  history.entries.length + packets.length ≤ history.capacity

/-- Earlier prepared ack-eliciting packets consume flight capacity. With no
prepared flight records, the builder itself may use a full flight ring to
send a non-eliciting packet. -/
def mayAttempt (cap committed staged : Nat) : Prop :=
  staged = 0 ∨ staged < cap - committed

/-- The packet builder admits a new eliciting packet only when the
committed flight ring currently has space. -/
def BuildAdmission (cap committed : Nat) (packet : Packet) : Prop :=
  packet.ackEliciting = true → committed < cap

def PackedHistoryInfo (packet : Packet) (info : Nat) : Prop :=
  info % 4 = packet.space.index ∧
  info / 4 % 2 = 0 ∧
  (info / 8 % 2 = 1 ↔ packet.ackEliciting = false) ∧
  info < 16

def entryOffset (historyOffset occupied : Nat) : Nat :=
  historyOffset + 24 * occupied

end Quic.Datagram
