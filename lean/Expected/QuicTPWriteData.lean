import Expected.QuicTPWriteRegions
import Reference.QuicHeapAlloc
import Reference.QuicTPWrite

namespace Quic.TPWrite.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)

/-- The original CID is consumed only on the server path. -/
structure Inputs (b : Buffers) (m : Bytes) (x : Input) : Prop where
  valid : Valid x
  idle : readLE m (b.config.toNat + 80) 8 = x.idle.val
  maxData : readLE m (b.config.toNat + 104) 8 = x.maxData.val
  streamData : readLE m (b.config.toNat + 112) 8 = x.streamData.val
  maxStreams : readLE m (b.config.toNat + 120) 8 = x.maxStreams.val
  role : readLE m (b.connection.toNat + 16) 8 = x.server.toNat
  source : ∀ i (h : i < x.source.length), m (b.connection.toNat + 96 + i) = x.source[i]
  length : x.server = true → readLE m (b.connection.toNat + 232) 8 = x.original.length
  original : ∀ i (h : i < x.original.length), m (b.connection.toNat + 240 + i) = x.original[i]

def packet (b : Buffers) (before after : Bytes) (start : Nat) (wire : List UInt8) :=
  start + wire.length ≤ 88 ∧
  ∀ i < 88, after ((b.answer + 8).toNat + i) =
    if i < start then before ((b.answer + 8).toNat + i)
    else wire[i - start]?.getD (before ((b.answer + 8).toNat + i))

def outcome (b : Buffers) (before after : Bytes) (x : Input) : Prop :=
  ∃ valid : Valid x, packet b before after 0 (reference x valid) ∧
    readLE after b.answer.toNat 8 = (reference x valid).length

end Quic.TPWrite.Registered
