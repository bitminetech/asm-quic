import Expected.QuicFrameAckOutput
import Expected.QuicFrameAckRecoveryLayout
import Expected.QuicOnAckLimits

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open OnAck.Registered (Batch)
variable {p : Profile} {b : Buffers} {a : OnAck.Registered.Buffers} {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input} {m t : Bytes}

/-- The arena owner supplies the persistent recovery invariants only when
    parsing actually yields an ACK. The parser builds the temporary words. -/
def Owner (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (x : Packet) (m : Bytes) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  ∀ n q, x.result = .ack n q → RecoveryState p b a m q d loss

structure Handed (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (m s : Bytes) (q : Request) (d : Batch) (loss : DetectLoss.Expected.Input) : Prop where
  state : ∀ v : Address, b.state.Contains v → s v.toNat = m v.toNat
  words : Words (b.locals p) s (ackWords p b q)
  array : Words b.workspace s (rows q.ranges.reverse)
  request : d.q = recoveryRequest q
  ranges : d.ranges = q.ranges.map Range.receipt
  nonempty : d.q.count ≠ 0
  valid : d.Valid p a s loss

def DeliveredState (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (m t : Bytes) (q : Request) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  ∃ s out, Handed p b a m s q d loss ∧ d.Accounting a s ∧
    d.result a s loss out ∧ d.Commit a s loss out ∧
    ∀ v : Address, b.state.Contains v → t v.toNat = out v.toNat

end Quic.FrameAck.Registered
