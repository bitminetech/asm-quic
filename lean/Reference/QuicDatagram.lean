import Reference.QuicHistoryReserve
import Reference.QuicSpace

namespace Quic.Datagram

open Quic.HistoryReserve (Entry History)
open Quic.Space (PacketNumberSpace)

/-- Metadata from a finalized packet. The protected bytes and the sender's
frame and recovery effects are supplied by the packet implementation. -/
structure Packet where
  number : Nat
  space : PacketNumberSpace
  ackEliciting : Bool

/-- The packed history word contains the packet space and affirmative
non-eliciting provenance for the RTT sample in RFC 9002 §5.1. The ACK
state starts clear. -/
def historyInfo (packet : Packet) : Nat :=
  packet.space.index + (if packet.ackEliciting then 0 else 8)

/-- RFC 9002 §7.6.2 and Appendix B.8 consume acknowledgements of packets
between the loss endpoints, regardless of the packet's frame types. -/
def historyEntry (now : Nat) (packet : Packet) : Entry :=
  ⟨packet.number, now, packet.space.index, false⟩

def publish (now : Nat) (packets : List Packet) (history : History) : History :=
  ⟨history.capacity, history.entries ++ packets.map (historyEntry now)⟩

def flightCount (packets : List Packet) : Nat :=
  (packets.filter (·.ackEliciting)).length

end Quic.Datagram
