import Reference.QuicAddRef
import Reference.QuicRefStream

namespace Quic.StreamRef

/-- Stream control frames carry the kind, generation and slot of the stream.
    The flags and offset/length fields are zero. The existing field widths
    retain only the low bits of each input. -/
def reference (kind : BitVec 64) (generation : BitVec 32) (slot : BitVec 64) :
    AddRef.FrameRef :=
  AddRef.pack kind 0 (generation.setWidth 64) slot 0

/-- After a successful append, the packet count advances and the frame
    reference occupies the previously unoccupied slot. -/
def packetByte (before : Nat → BitVec 8) (count : Nat) (kind : BitVec 64)
    (generation : BitVec 32) (slot : BitVec 64) (i : Nat) : BitVec 8 :=
  AddRef.append before count (reference kind generation slot) i

def generationOffset : Nat := RefStream.streamGenerationOffset

end Quic.StreamRef
