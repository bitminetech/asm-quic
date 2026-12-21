import Expected.QuicOnAckExecution
import Proofs.QuicOnAckRound

namespace Quic.OnAck.Registered
open Quic.HeapFree.Registered (Event)

variable {α : Type}

theorem costAppend (charge : α → Nat) (xs ys : List (Observation α)) :
    cost charge (xs ++ ys) = cost charge xs + cost charge ys := by
  simp only [cost,List.map_append,List.sum_append]

theorem costSteps (charge : α → Nat) (xs : List Event) :
    cost charge (xs.map Observation.step) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + cost charge (xs.map Observation.step) = xs.length + 1
    rw [ih,Nat.add_comm]

def visitLimit (b : Buffers) (rs : List Range) := 80 + 12*rs.length + budgetGone b

end Quic.OnAck.Registered
