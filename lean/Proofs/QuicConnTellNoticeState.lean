import Proofs.QuicConnTellValues
import Proofs.QuicConnTellNotice
import Proofs.QuicConnTellCosts

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc (Bytes)

def notification (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) : NoticeSite → Bytes
  | .opened => openedMemory b m q c
  | .failed => closedMemory b m q c false
  | .closed => closedMemory b m q c true

theorem boundAppend {α : Type} {w : α → Nat} {xs ys : List (Observation α)} {i j : Nat}
    (first : cost w xs ≤ i) (last : cost w ys ≤ j) : cost w (xs ++ ys) ≤ i+j :=
  by rw [costAppend];exact Nat.add_le_add first last

theorem boundInject {α β : Type} (f : α → β) (w : β → Nat) (xs : List (Observation α))
    {n : Nat} (h : cost (w ∘ f) xs ≤ n) : cost w (injectLog f xs) ≤ n :=
  by rw [costInject];exact h

end Quic.ConnTell.Registered
