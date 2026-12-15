import Proofs.QuicStreamLostFields

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {p : Profile} (d : Data p)

theorem Data.chosen : d.start = if d.q.first < d.s.acknowledged then d.s.acknowledged else d.q.first :=
  rfl

theorem Data.skipTest (live : d.key.reset = false) :
    d.q.stop.toNat ≤ d.start.toNat ↔ d.key.needed = false := by
  change _ ↔ (!d.key.reset && decide (d.start < d.q.stop)) = false
  rw [live]
  simp [BitVec.lt_def]

theorem Data.noInsert (skip : d.key.needed = false) (f : RangesAdd.Registered.Model p) :
    Nested f d.key [] := by
  simp [Nested,skip]

end Quic.StreamLoss.Registered
