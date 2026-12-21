import Expected.QuicStreamTellFinishChanges

namespace Quic.StreamTell.Registered

open Quic.HeapAlloc (Bytes Heap)

/-- The exact input to destruction agrees at every arena byte with the
    credited state. StreamFree supplies both the directory update and
    allocator ownership for the two remaining chains. -/
def Retired (b : Buffers) (m u : Bytes) (tx : List Nat) (xs : List Segment) :=
  ∃ actual final, Matches b.extent actual m ∧ Matches b.extent u final ∧
    ∃ h : Heap actual b.extent, StreamFree.Input b.layout h tx (xs.map Segment.block) ∧
      StreamFree.Registered.Outcome h b.layout tx (xs.map Segment.block) final

end Quic.StreamTell.Registered
