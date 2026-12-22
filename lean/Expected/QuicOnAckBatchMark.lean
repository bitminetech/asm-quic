import Expected.QuicOnAckRows
import Expected.QuicRingTidyByteBridge
import Reference.QuicOnAckRecords

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
def batchMark (u : Bytes) (v : Address) (row : Receipt) :=
  if row.info &&& 67108864 = 0 then u else written u (v+16) (row.info ||| 134217728)

end Quic.OnAck.Registered
