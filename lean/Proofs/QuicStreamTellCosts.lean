import Proofs.QuicStreamTellLift

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)

variable {α : Type}

theorem costAppend (w : α → Nat) (xs ys : List (Observation α)) :
    cost w (xs ++ ys) = cost w xs + cost w ys := by
  simp only [cost,List.map_append,List.sum_append]

theorem costSteps (w : α → Nat) (es : List Event) :
    cost w (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.length_cons]
    change 1 + cost w (es.map Observation.step) = _
    rw [ih,Nat.add_comm]

end Quic.StreamTell.Registered
