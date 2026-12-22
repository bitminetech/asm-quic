import Expected.QuicFrameAck
import Reference.QuicV3
import Requirements.QuicV2

namespace Quic.FrameAck

abbrev Wire := List UInt8

def triple (wire : Wire) : Option (Nat × Nat × Nat × Wire) := do
  let (x,xs) ← decode wire
  let (y,ys) ← decode xs
  let (z,zs) ← decode ys
  pure (x,y,z,zs)

end Quic.FrameAck
