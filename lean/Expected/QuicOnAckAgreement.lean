import Expected.QuicOnAckBatch
import Expected.QuicOnAckMarked

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

namespace Batch
def ack (d : Batch) : Ack := ⟨d.q.space.toNat,d.ranges,d.q.delay⟩
def retained (d : Batch) := d.hist.map Receipt.retained
def live (d : Batch) := (d.rows.filter Receipt.occupied).map Receipt.packet
def matching (d : Batch) := (d.rows.filter fun r => r.newly d.q.space d.ranges).map Receipt.packet
def markedHistory (d : Batch) :=
  (d.hist.map (Receipt.checked d.q.space d.ranges)).map (fun row => row.retained.row)

def ReceiptAgreement (d : Batch) (b : Buffers) (m : Bytes) :=
  ∀ (s : State) (now : Nat) (first : Range), d.ranges.head? = some first →
    first.largest < 2^62 → s.largestAcked d.q.space.toNat = optional (prior b m d.k) →
    let after := (process s now d.ack d.retained).state
    optional (prior b (d.updated b m) d.k) = after.largestAcked d.q.space.toNat ∧
    d.markedHistory = after.history

variable {d : Batch} {m : Bytes} {b : Buffers}

end Batch
end Quic.OnAck.Registered
