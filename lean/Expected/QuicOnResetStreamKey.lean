import Expected.QuicOnResetStreamOwned

namespace Quic.OnResetStream.Registered

open Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

def dropKey {b : Buffers} {m : Bytes} {r : Resources b m} (p : Profile) (o : Owned r) :
    StreamDropRx.Registered.Public :=
  ⟨b.drop p,(resolved r).offset,o.rx,
    o.heap.start,o.heap.top,(· ∈ o.heap.blocks),o.heap.freeList⟩

end Quic.OnResetStream.Registered
