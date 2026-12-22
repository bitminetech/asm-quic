import Expected.QuicCCLostContract
import Expected.QuicDetectLossDecisions
import Expected.QuicDetectLossKids
import Expected.QuicOnAckDetectData
import Expected.QuicOnAckOverlay
import Expected.QuicOnLossTimerDetectorData
import Expected.QuicPersistentCongestionLinked

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Effect Input)
def Detected (b : Buffers) (x : DetectLoss.Expected.Input) (m t : Bytes) :=
  ∃ initial out, RecordGone.Same b.extent initial (arenaBytes b m) ∧
    DetectLoss.Registered.Effect b.extent b.conn x initial out ∧ RecordGone.Same b.extent (arenaBytes b t) out ∧
    ∀ v : Address, ¬ b.state.Contains v → t v.toNat = m v.toNat

end Quic.OnAck.Registered
