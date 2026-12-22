import Expected.QuicDetectLossInput
import Expected.QuicOnAckRecordLink
import Expected.QuicOnAckRows

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
def ringCount (b : Buffers) (m : Bytes) := wordAt m (b.connection+2216)

structure RingView (b : Buffers) (m : Bytes) (r : Ring) (count : Nat) : Prop where
  base : (sent b m).toNat = r.base
  cap : (capacity b m).toNat = r.capacity
  head : (wordAt m (b.connection+2208)).toNat = r.head
  size : (ringCount b m).toNat = count
  bounded : count ≤ r.capacity
  limit : r.capacity ≤ 131071
  start : count ≠ 0 → r.head < r.capacity
  aligned : r.base % 8 = 0
  afterConn : count ≠ 0 → b.conn+2520 ≤ r.base
  fits : r.base+128*r.capacity ≤ b.extent

def slotPtr (b : Buffers) (r : Ring) (i : Nat) := b.arena + BitVec.ofNat 64 (r.slot i)

namespace RingView

variable {b : Buffers} {m : Bytes} {r : Ring} {i n : Nat}

end RingView
end Quic.OnAck.Registered
