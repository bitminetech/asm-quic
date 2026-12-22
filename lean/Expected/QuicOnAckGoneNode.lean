import Expected.QuicOnAckBatchMark
import Expected.QuicOnAckLoan
import Expected.QuicOnAckRegions
import Expected.QuicOnAckRingView
import Expected.QuicRecordGoneResident

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.RecordGone (readLE Inside)
def arenaBytes (b : Buffers) (m : Bytes) : Bytes := fun i => m (b.arena.toNat+i)

structure NodeTable (b : Buffers) (m : Bytes) : Prop where
  size : readLE (arenaBytes b m) 0 8 = b.extent
  table : Inside b.extent (readLE (arenaBytes b m) 912 8) (2520 * readLE (arenaBytes b m) 920 8)
  index : ∃ i < readLE (arenaBytes b m) 920 8, b.conn = readLE (arenaBytes b m) 912 8 + 2520*i
  live : readLE (arenaBytes b m) (b.conn+4) 4 = 1

end Quic.OnAck.Registered
