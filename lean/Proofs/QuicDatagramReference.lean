import Requirements.QuicDatagram

namespace Quic.Datagram

open Quic.HistoryReserve (History)

theorem publish_count_and_capacity (now : Nat) (packets : List Packet) (history : History)
    (reserved : Reserved history packets) :
    (publish now packets history).entries.length = history.entries.length + packets.length ∧
      (publish now packets history).entries.length ≤ history.capacity := by
  simp [publish, Reserved] at *
  exact reserved

theorem entry_fits (historyOffset occupied capacity : Nat) (room : occupied < capacity) :
    entryOffset historyOffset occupied + 24 ≤ historyOffset + 24 * capacity := by
  unfold entryOffset
  omega

theorem prepare_preserves_flight_capacity (cap committed : Nat) (staged : List Packet)
    (packet : Packet) (fits : committed + flightCount staged ≤ cap)
    (gate : mayAttempt cap committed (flightCount staged))
    (admission : BuildAdmission cap committed packet) :
    committed + flightCount (staged ++ [packet]) ≤ cap := by
  cases h : packet.ackEliciting
  · simpa [flightCount, List.filter_append, h] using fits
  · have room := admission h
    simp [flightCount, List.filter_append, h]
    change committed + (staged.filter (·.ackEliciting)).length ≤ cap at fits
    rcases gate with noStaged | stillRoom
    · change (staged.filter (·.ackEliciting)).length = 0 at noStaged
      omega
    · change (staged.filter (·.ackEliciting)).length < cap - committed at stillRoom
      omega

theorem encode_space_preserves_ack_clear (now : Nat) (packet : Packet) :
    (historyEntry now packet).space < 4 ∧ (historyEntry now packet).acknowledged = false := by
  obtain ⟨_, space, _⟩ := packet
  cases space <;> simp [historyEntry, Quic.Space.PacketNumberSpace.index]

theorem history_info_classifies (packet : Packet) :
    PackedHistoryInfo packet (historyInfo packet) := by
  obtain ⟨_, space, eliciting⟩ := packet
  cases space <;> cases eliciting <;>
    simp [PackedHistoryInfo, historyInfo, Quic.Space.PacketNumberSpace.index]

#print axioms history_info_classifies
#print axioms publish_count_and_capacity
#print axioms entry_fits
#print axioms prepare_preserves_flight_capacity
#print axioms encode_space_preserves_ack_clear

end Quic.Datagram
