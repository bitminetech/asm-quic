import Expected.QuicConnTellData
import Expected.QuicConnTellVisitCall

namespace Quic.ConnTell.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamTell.Registered (Matches ArenaEffect)

/-- A visit makes the registered stream transition on the entire arena. Stack
    staging can change the byte map only outside the arena on entry. -/
def VisitEffect (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p)
    (prior : List Nat) (x : Stream) (xs : List Stream) (tx : Nat → List Nat)
    (q : Request) (c : Cursor) (m t : Bytes) :=
  ∃ src dst, Matches b.extent src (localBytes b m) ∧
    ArenaEffect (z.args b calls prior x xs) (tx x.index) (call q x) (prepare c x) src dst ∧
    Matches b.extent (localBytes b t) dst

end Quic.ConnTell.Registered
