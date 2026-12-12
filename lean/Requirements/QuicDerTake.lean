import Requirements.QuicDerNext
import Reference.QuicDerTake

namespace Quic.DerTake

/-- Apply the requested identifier to the canonical QUIC header requirements. -/
def bounded (input : ByteArray) (tag : UInt64) : Option DerNext.Content := do
  let h ← DerNext.bounded input
  if h.tag.toNat = tag.toNat then some h else none

end Quic.DerTake
