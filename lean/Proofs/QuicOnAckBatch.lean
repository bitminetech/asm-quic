import Expected.QuicOnAckBatch
import Proofs.QuicOnAckPostScan
import Proofs.QuicOnAckGoneKey
import Proofs.QuicOnAckCost

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)

namespace Batch

variable (d : Batch) (b : Buffers) (m : Bytes)

theorem stamped : hasStamp (d.evidence b m) :=
  scanStamp _ _ _ _ _ _

theorem Agrees.evidenceEq {d : Batch} {p : Profile} {b : Buffers} {m t : Bytes}
    {x y : DetectLoss.Expected.Input} (h : d.Agrees p b m t x y) :
    d.evidence b m = d.evidence b t := by
  unfold evidence
  rw [h.high,h.first]

end Batch
end Quic.OnAck.Registered
