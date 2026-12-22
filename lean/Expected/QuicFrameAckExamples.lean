import Expected.QuicFrameAckSegment
import Expected.QuicFrameAckCosts

namespace Quic.FrameAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load)
open Quic.OnAck.Registered (Batch)

def ExampleAt (p : Profile) (out : Outcome) :=
  ∃ (l : Load p) (calls : Calls p) (b : Buffers) (m t : Bytes) (x : Packet) (edge : Edge)
    (z : OnAck.Registered.Buffers) (nested : OnAck.Registered.Calls p)
    (d : Batch) (loss : DetectLoss.Expected.Input),
    edge ∈ (linkMap p).incoming ∧ l.linkedCall = edge.site ∧
    l.linkedEntry = (linkMap p).entry ∧ Resolved l calls ∧ Located l calls b ∧ Geometry p b ∧
    EndValid b ∧ x.Valid b m ∧ x.Valid b t ∧ x.result = out ∧
    m (b.connection.toNat+24) = 24 ∧ t (b.connection.toNat+24) = 47 ∧
    m (b.work.toNat+128) = 0 ∧ t (b.work.toNat+128) = 121 ∧
    RecoveryLayout p b z ∧ OnAck.Registered.Resolved (calls (recoverSite p)) nested ∧
    OnAck.Registered.Located (calls (recoverSite p)) nested z ∧ OnAck.Registered.Geometry p z ∧
    Owner p b z x m d loss ∧ Owner p b z x t d loss ∧ Shared p b z x d m t loss loss

def Examples (p : Profile) :=
  ExampleAt p (.ack 4 ⟨0,0,[⟨0,0⟩]⟩) ∧
  ExampleAt p (.ack 9 ⟨0,0,[⟨2,2⟩,⟨0,0⟩]⟩) ∧
  ExampleAt p .truncated ∧ ExampleAt p (.frameEncoding 4) ∧
  ExampleAt p (.protocolViolation 3)

end Quic.FrameAck.Registered
