namespace Quic.HistoryReserve

structure Endpoint where
  time : Nat
  live : Bool
  ackEliciting : Bool
  deriving DecidableEq, Repr

structure Entry where
  number : Nat
  time : Nat
  space : Nat
  acknowledged : Bool
  deriving DecidableEq, Repr

structure History where
  capacity : Nat
  entries : List Entry
  deriving DecidableEq, Repr

def Eligible (endpoint : Endpoint) : Prop :=
  endpoint.live = true ∧ endpoint.ackEliciting = true

def Keep (ring : List Endpoint) (entry : Entry) : Prop :=
  ∃ packet ∈ ring, Eligible packet ∧ packet.time ≤ entry.time

/-- Keep the send timestamp of any history entry at or after a live
ack-eliciting packet for the RFC 9002 §5.1 largest acknowledged packet.
This also preserves all §7.6.2 acknowledgement barriers. Equal timestamps,
packet spaces and the current ACK state do not distinguish entries. -/
def mandatorySuffix (ring : List Endpoint) (history : List Entry) : List Entry :=
  history.filter (fun entry =>
    ring.any fun p => p.live && p.ackEliciting && decide (p.time ≤ entry.time))

def payloadCapacity (order : Nat) : Nat := (2 ^ order - 16) / 24

/-- The order is obtained from the allocator for this request, with none
representing failure to acquire a larger block while the current block is held.
This value-level reference leaves allocator memory effects to the heap contract. -/
def reserve (history : History) (ring : List Endpoint)
    (slots : Nat) (allocatedOrder : Option Nat) : Option History :=
  if history.entries.length + slots ≤ history.capacity then
    some history
  else
    let entries := mandatorySuffix ring history.entries
    let need := entries.length + slots
    if need ≤ history.capacity then
      some ⟨history.capacity, entries⟩
    else
      allocatedOrder.bind fun order =>
        if need ≤ payloadCapacity order then some ⟨payloadCapacity order, entries⟩
        else none

end Quic.HistoryReserve
