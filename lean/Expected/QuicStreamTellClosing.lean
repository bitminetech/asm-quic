import Expected.QuicStreamTellRetired

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)

def Closing (b : Buffers) (tx : List Nat) (q : Request) (s : State) (m dst : Bytes) :=
  let effect := finishArena b.layout q s m
  if willRelease q s then
    ∃ credited, Matches b.extent credited effect ∧ Retired b credited dst tx s.queue
  else Matches b.extent dst effect

end Quic.StreamTell.Registered
