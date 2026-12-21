import Expected.QuicStreamTellClosing

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)

def FinalChanges (b : Buffers) (tx : List Nat) (q : Request) (s : State) (m dst : Bytes) :=
  ∃ mid out more, NoticeChanges b.layout b.extent q notices m s mid out more ∧
    if more then Closing b tx q out mid dst else dst = mid

def FlowChanges (b : Buffers) (tx : List Nat) (q : Request) (s : State) (m dst : Bytes) :=
  ∃ mid out more, ReceiveChanges b.layout b.extent q m s mid out more ∧
    if more then FinalChanges b tx q out mid dst else dst = mid

end Quic.StreamTell.Registered
