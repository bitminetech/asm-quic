import Expected.QuicFrameAckRows
import Expected.QuicOnAckBatch

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open OnAck.Registered (Batch Ranges)
def ackAt (p : Profile) := sharedOffset p + 80

def ackWords (p : Profile) (b : Buffers) (q : Request) : Slots :=
  [(ackAt p+24,BitVec.ofNat 64 q.delay),(ackAt p+16,BitVec.ofNat 64 q.ranges.length),
   (ackAt p+8,BitVec.ofNat 64 q.space),(ackAt p,BitVec.ofNat 64 b.conn)]

def recoveryRequest (q : Request) : OnAck.Registered.Request :=
  ⟨BitVec.ofNat 64 q.space,BitVec.ofNat 64 q.ranges.length,BitVec.ofNat 64 q.delay⟩

structure RecoveryLayout (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers) : Prop where
  entry : a.entry = b.child .recovery
  sp : a.sp = childSP p b
  arena : a.arena = b.arena
  extent : a.extent = b.extent
  conn : a.conn = b.conn
  request : a.request = cell p b (ackAt p)
  addr : a.ranges = b.work + 128
  size : a.rangeExtent = 12208

variable {p : Profile} {b : Buffers} {m t : Bytes} {a : OnAck.Registered.Buffers} {q : Request} {d : Batch} {loss : DetectLoss.Expected.Input} {size nextPN space used : Nat}

/-- Recovery's persistent and sent-record invariants are supplied by the arena
    owner. The parser supplies all four request words and the full range array. -/
structure RecoveryState (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (m : Bytes) (q : Request) (d : Batch) (loss : DetectLoss.Expected.Input) : Prop where
  request : d.q = recoveryRequest q
  ranges : d.ranges = q.ranges.map Range.receipt
  choose : d.k.call = .choose
  space : d.q.space = d.k.value
  storage : ∀ t : Bytes, (∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat) →
    Ranges a d.q t 0 d.ranges →
    OnAck.Registered.Table a (d.updated a t) d.hist ∧
    OnAck.Registered.SentStorage a d.q d.ranges d.ring d.rows (d.marked a t) ∧
    ∀ u, d.retired a t u → OnAck.Registered.PostStorage p a d.q d.ring loss (d.evidence a t) u

end Quic.FrameAck.Registered
