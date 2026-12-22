import Expected.QuicOnAckShared
import Expected.QuicOnAckStack
import Expected.QuicStreamFreeView

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
structure Request where
  space : Address
  count : Address
  delay : Address
  deriving DecidableEq, Repr

structure Arguments (b : Buffers) (m : Bytes) (q : Request) : Prop where
  conn : wordAt m b.request = BitVec.ofNat 64 b.conn
  space : wordAt m (b.request+8) = q.space
  count : wordAt m (b.request+16) = q.count
  delay : wordAt m (b.request+24) = q.delay

end Quic.OnAck.Registered
