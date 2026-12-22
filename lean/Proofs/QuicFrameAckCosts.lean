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

abbrev Nested (α : Type) := Sum (List Obs)
  (Sum SpaceLog (Sum (List Vget.TraceEvent) (Sum (List Vget.TraceEvent) α)))

def chargeNested {α : Type} (price : α → Nat) : Nested α → Nat :=
  Sum.elim List.length (spaceCharge (Sum.elim List.length (Sum.elim List.length price)))

theorem cost_append {α : Type} (price : α → Nat) (xs ys : List (Observation α)) :
    cost price (xs ++ ys) = cost price xs + cost price ys := by
  simp only [cost,List.map_append,List.sum_append]

theorem cost_tail {α : Type} (price : α → Nat) (earlier setup call tail : List (Observation α))
    (one zero : Observation α) (limit : Nat) (bound : cost price [one] ≤ limit) :
    cost price (earlier ++ (setup ++ (call ++ ([one] ++ tail)))) ≤
      cost price (earlier ++ (setup ++ (call ++ ([zero] ++ tail)))) + limit := by
  simp only [cost_append]
  omega

/-- Recovery may read public history and loss metadata after the temporary
    request and range array have been initialized. No agreement on the
    previous temporary contents is required. -/
def Shared (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers) (x : Packet)
    (d : Batch) (m t : Bytes) (loss loss' : DetectLoss.Expected.Input) :=
  ∀ n q, x.result = .ack n q → ∀ s u, Handed p b a m s q d loss →
    Handed p b a t u q d loss' → d.Agrees p a s u loss loss'

end Quic.FrameAck.Registered
