import Proofs.QuicDiscardSpaceRecordBounds
import Reference.QuicStreamLost

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)

theorem word_bytes (m : Bytes) (d : Nat) (v : Address) :
    StreamLost.writeWord m d v = DropSpaceRecords.writeWord m d v.toNat := by
  funext i
  by_cases hi : d ≤ i ∧ i < d + 8
  · simp [StreamLost.writeWord,DropSpaceRecords.writeWord,hi,Vector.getD,
      show i-d < 8 by omega]
  · simp [StreamLost.writeWord,DropSpaceRecords.writeWord,hi]

theorem mark_bytes (m : Bytes) (q : DropSpaceRecords.Request) :
    StreamLost.writeWord m (space q) 4 = mark m q := word_bytes m (space q) 4

end Quic.DiscardSpace.Registered
