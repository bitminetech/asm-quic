import Expected.QuicOnStopSendingOwned

namespace Quic.OnStopSending.Registered

open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

def dropKey {b : Buffers} {m : Bytes} {r : Resources b m} (p : Profile) (o : Owned r) :
    StreamDrop.Registered.Public :=
  ⟨b.drop p,(resolved r).offset,o.tx,o.rx,
    StreamDrop.receiveDone (resolved r).arena (resolved r).offset,
    o.heap.start,o.heap.top,(· ∈ o.heap.blocks),o.heap.freeList⟩

end Quic.OnStopSending.Registered
