import Proofs.QuicFrameAckSegment
import Proofs.QuicFrameAckRecoveryPost

namespace Quic.FrameAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load)
open Quic.OnAck.Registered (Batch)

def ExampleAt (p : Profile) (tag : UInt8) (out : Outcome) :=
  ∃ (l : Load p) (calls : Calls p) (b : Buffers) (m : Bytes) (x : Packet) (edge : Edge)
    (z : OnAck.Registered.Buffers) (nested : OnAck.Registered.Calls p)
    (d : Batch) (loss : DetectLoss.Expected.Input),
    edge ∈ (linkMap p).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap p).entry ∧ Resolved l calls ∧ Located l calls b ∧ Geometry p b ∧
    EndValid b ∧ x.Valid b m ∧ x.result = out ∧ m (b.connection.toNat+24) = tag ∧
    RecoveryLayout p b z ∧ OnAck.Registered.Resolved (calls (recoverSite p)) nested ∧
    OnAck.Registered.Located (calls (recoverSite p)) nested z ∧ OnAck.Registered.Geometry p z ∧
    Owner p b z x m d loss

def Examples (p : Profile) := ∀ privateByte : Bool,
  let tag : UInt8 := if privateByte then 47 else 24
  ExampleAt p tag (.ack 4 ⟨0,0,[⟨0,0⟩]⟩) ∧
  ExampleAt p tag (.ack 9 ⟨0,0,[⟨2,2⟩,⟨0,0⟩]⟩) ∧
  ExampleAt p tag .truncated ∧ ExampleAt p tag (.frameEncoding 4) ∧
  ExampleAt p tag (.protocolViolation 3)

end Quic.FrameAck.Registered
