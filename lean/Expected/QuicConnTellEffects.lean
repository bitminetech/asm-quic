import Expected.QuicConnTellChain

namespace Quic.ConnTell.Registered
open Quic.Put24.Contract (Profile)
open Quic.StreamTell.Registered (Matches put)
open Quic.HeapAlloc (Bytes)

def ArenaEffect (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p)
    (m t : Bytes) (q : Request) (c : Cursor) (xs : List Stream) (tx : Nat → List Nat) : Plan → Prop
  | .idle => Matches b.extent (localBytes b t) (localBytes b m)
  | .silent | .finish _ => Matches b.extent (localBytes b t)
      (put (localBytes b m) (b.layout.conn+72) (clearGone c).flags)
  | .streams => Chain p b calls z tx q c [] xs m t
  | .connect => ∃ mid, Matches b.extent (localBytes b mid)
      (put (localBytes b m) (b.layout.conn+72) (announce c).flags) ∧
      Chain p b calls z tx q (announce c) [] xs mid t

def executionBudget (tx : Nat → List Nat) (xs : List Stream) := 1500 + walkBudget tx 0 xs

end Quic.ConnTell.Registered
