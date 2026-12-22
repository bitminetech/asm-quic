import Expected.QuicFrameAckShared
import Expected.QuicStreamFreeView

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
structure Input where
  space : Address
  kind : Address
  first : Address
  deriving DecidableEq, Repr

structure Arguments (b : Buffers) (m : Bytes) (q : Input) : Prop where
  conn : wordAt m b.request = BitVec.ofNat 64 b.conn
  space : wordAt m (b.request+8) = q.space
  kind : wordAt m (b.request+16) = q.kind
  first : wordAt m (b.request+24) = q.first
  stop : wordAt m (b.request+32) = BitVec.ofNat 64 b.stop

end Quic.FrameAck.Registered
