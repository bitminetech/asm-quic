import Proofs.QuicOnAckRecordMatch
import Proofs.QuicOnAckRows

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordWritten)

def batchMark (u : Bytes) (v : Address) (row : Receipt) :=
  if row.info &&& 67108864 = 0 then u else written u (v+16) (row.info ||| 134217728)

theorem batchMark_info (h : RowData b u v row) :
    wordAt (batchMark u v row) (v+16) = row.markedInfo := by
  unfold batchMark Receipt.markedInfo
  split
  · exact h.info
  exact wordWritten _ _ _

end Quic.OnAck.Registered
