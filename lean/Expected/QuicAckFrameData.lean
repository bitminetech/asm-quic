import Expected.QuicAckFrameRegions
import Reference.QuicHeapAlloc

namespace Quic.AckFrame.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)

/-- Only the initialized portion of the range array is constrained. -/
structure Inputs (b : Buffers) (m : Bytes) (x : Input) : Prop where
  valid : Valid x
  start : readLE m b.request.toNat 8 = x.start
  clock : readLE m (b.request.toNat + 8) 8 = x.now
  space : readLE m (b.request.toNat + 16) 8 = x.space
  received : readLE m (b.space.toNat + 32) 8 = x.received
  count : readLE m (b.space.toNat + 72) 8 = x.rest.length + 1
  ranges : ∀ i r, (x.first :: x.rest)[i]? = some r →
    readLE m (b.space.toNat + (80 + 16*i)) 8 = r.low.val ∧
    readLE m (b.space.toNat + (88 + 16*i)) 8 = r.high.val

def packet (b : Buffers) (before after : Bytes) (start : Nat) (wire : List UInt8) :=
  start + wire.length ≤ 1184 ∧
  ∀ i < 1184, after (b.state.toNat + i) =
    if i < start then before (b.state.toNat + i)
    else wire[i - start]?.getD (before (b.state.toNat + i))

def outcome (b : Buffers) (before after : Bytes) (x : Input) : Prop :=
  ∃ wire, reference x = .ok wire ∧ packet b before after x.start wire ∧
    readLE after b.answer.toNat 8 = (if wire.isEmpty then 0 else x.start + wire.length)

end Quic.AckFrame.Registered
