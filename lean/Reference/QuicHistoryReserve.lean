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

def Eligible (first : Option Nat) (endpoint : Endpoint) : Prop :=
  endpoint.live = true ∧ endpoint.ackEliciting = true ∧
    ∃ sample ∈ first, sample < endpoint.time

def Keep (first : Option Nat) (ring : List Endpoint) (entry : Entry) : Prop :=
  ∃ packet ∈ ring, Eligible first packet ∧ packet.time < entry.time

/-- RFC 9002 §7.6.2 requires the open time interval between the two losses
to be free of acknowledgements, including those in other packet spaces.
The chronological suffix is determined semantically from all potential
lower endpoints. Packet space and ACK state play no role in reclamation. -/
def mandatorySuffix (first : Option Nat) (ring : List Endpoint)
    (history : List Entry) : List Entry :=
  history.filter (fun entry =>
    ring.any fun p =>
      match first with
      | none => false
      | some sample => p.live && p.ackEliciting && decide (sample < p.time ∧ p.time < entry.time))

def payloadCapacity (order : Nat) : Nat := (2 ^ order - 16) / 24

/-- The order is obtained from the allocator for this request, with none
representing failure to acquire a larger block while the current block is held.
This value-level reference leaves allocator memory effects to the heap contract. -/
def reserve (history : History) (first : Option Nat) (ring : List Endpoint)
    (slots : Nat) (allocatedOrder : Option Nat) : Option History :=
  if history.entries.length + slots ≤ history.capacity then
    some history
  else
    let entries := mandatorySuffix first ring history.entries
    let need := entries.length + slots
    if need ≤ history.capacity then
      some ⟨history.capacity, entries⟩
    else
      allocatedOrder.bind fun order =>
        if need ≤ payloadCapacity order then some ⟨payloadCapacity order, entries⟩
        else none

end Quic.HistoryReserve
