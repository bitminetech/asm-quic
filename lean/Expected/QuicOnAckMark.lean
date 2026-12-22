import Expected.QuicOnAckExecution
import Expected.QuicOnAckMaximum

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
def saveLargest (b : Buffers) (m : Bytes) (k : SpaceID) :=
  written m (k.ptr b+16) (largest b m)

end Quic.OnAck.Registered
