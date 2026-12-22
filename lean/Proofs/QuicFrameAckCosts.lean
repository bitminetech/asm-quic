import Expected.QuicFrameAckCosts
import Expected.QuicFrameAckSpaceCall
import Expected.QuicFrameAckPair
import Expected.QuicFrameAckVarint
import Expected.QuicV3Baseline
import Proofs.QuicFrameAckRecoveryPost

namespace Quic.FrameAck.Registered
open Quic.Slot.Registered (Obs)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.OnAck.Registered (Batch)

theorem cost_append {α : Type} (price : α → Nat) (xs ys : List (Observation α)) :
    cost price (xs ++ ys) = cost price xs + cost price ys := by
  simp only [cost,List.map_append,List.sum_append]

theorem cost_tail {α : Type} (price : α → Nat) (earlier setup call tail : List (Observation α))
    (one zero : Observation α) (limit : Nat) (bound : cost price [one] ≤ limit) :
    cost price (earlier ++ (setup ++ (call ++ ([one] ++ tail)))) ≤
      cost price (earlier ++ (setup ++ (call ++ ([zero] ++ tail)))) + limit := by
  simp only [cost_append]
  omega

end Quic.FrameAck.Registered
