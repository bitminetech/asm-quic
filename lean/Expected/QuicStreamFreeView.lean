import Expected.QuicStreamFreeNested

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
def wordAt (m : Bytes) (v : Address) := BitVec.ofNat 64 (readLE m v.toNat 8)
def written (m : Bytes) (v value : Address) := (Write.mk v.toNat 8 value.toNat).apply m
variable {mem m t : Bytes} {v w x : Address}

end Quic.StreamFree.Registered
