import Expected.QuicPeerStreamEntry

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc

/-- The sequence of public allocation choices, stopping at the first
    exhausted allocation or the requested ordinal. -/
inductive Plan where
  | exhausted
  | last (off : Nat)
  | more (off : Nat) (next : Plan)

def plan (l : Layout) (bit : Nat) (m : Bytes) (k later : Nat) : Plan :=
  match StreamNew.selected l m with
  | none => .exhausted
  | some off =>
    match later with
    | 0 => .last off
    | rest + 1 => .more off (plan l bit (add l m bit k (off / StreamAt.stride)) (k+1) rest)

def turnBudget (l : Layout) := StreamNew.Registered.fuel l + 32
def loopBudget (l : Layout) (used : Nat) := (l.count - used + 1) * turnBudget l

end Quic.PeerStream.Registered
