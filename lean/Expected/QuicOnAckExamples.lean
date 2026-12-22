import Expected.QuicOnAckBatch

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load)

/-- Concrete placements and byte inputs for the empty, duplicate,
    first Handshake and retained ACK-only branches. -/
def ExampleAt (p : Profile) (tag : UInt8) (count flags : Address) :=
  ∃ (l : Load p) (calls : Calls p) (b : Buffers) (m : Bytes) (d : Batch)
    (x : DetectLoss.Expected.Input) (edge : Edge),
    edge ∈ (linkMap p).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap p).entry ∧ Resolved l calls ∧ Located l calls b ∧ Geometry p b ∧
    d.Valid p b m x ∧ m (b.connection.toNat+24) = tag ∧ d.q.count = count ∧
    (d.evidence b m).flags = flags

def Examples (p : Profile) := ∀ privateByte : Bool,
  let tag : UInt8 := if privateByte then 47 else 24
  ExampleAt p tag 0 0 ∧ ExampleAt p tag 1 0 ∧ ExampleAt p tag 1 8 ∧ ExampleAt p tag 1 5

end Quic.OnAck.Registered
