import Proofs.QuicStreamTellCosts

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)

variable {α : Type} {w : α → Nat} {xs ys : List (Observation α)} {m n : Nat}

theorem costJoin (first : cost w xs ≤ m) (last : cost w ys ≤ n) :
    cost w (xs ++ ys) ≤ m+n := by
  rw [costAppend]
  exact Nat.add_le_add first last

theorem costGuard {pre post : List Event} {k : Nat} (a : pre.length ≤ m)
    (b : cost w xs ≤ n) (c : post.length ≤ k) :
    cost w ((pre.map Observation.step ++ xs) ++ post.map Observation.step) ≤ m+n+k := by
  rw [costAppend,costAppend,costSteps,costSteps]
  exact Nat.add_le_add (Nat.add_le_add a b) c

theorem costFollow {post : List Event} (a : cost w xs ≤ m) (b : post.length ≤ n) :
    cost w (xs ++ post.map Observation.step) ≤ m+n :=
  costJoin a (by rw [costSteps];exact b)

end Quic.StreamTell.Registered
