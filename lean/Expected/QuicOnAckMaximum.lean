import Expected.QuicOnAckFields
import Expected.QuicOnAckSpaceLink

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
def SpaceID.ptr (k : SpaceID) (b : Buffers) := b.connection + k.offset
def largest (b : Buffers) (m : Bytes) := wordAt m (b.ranges+8)
def prior (b : Buffers) (m : Bytes) (k : SpaceID) := wordAt m (k.ptr b+16)

end Quic.OnAck.Registered
