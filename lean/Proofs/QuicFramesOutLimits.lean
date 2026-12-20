import Expected.QuicFramesOutData
import Proofs.QuicFramesOut

namespace Quic.FramesOut.Registered
open Put24.Contract (Profile)

theorem Geometry.validInput {p : Profile} {b : Buffers} (g : Geometry p b)
    (word : Word) (byte : Byte) :
    Valid (request b word byte) (initial b byte) := by
  refine ⟨g.start,rfl,g.slots,?_,g.ranges⟩
  change b.cryptoSent.toNat ≤ (StreamRead.snapshot byte b.source b.cryptoSize).length
  simpa [StreamRead.snapshot] using g.crypto

theorem Geometry.limits {p : Profile} {b : Buffers} (g : Geometry p b)
    (word : Word) (byte : Byte) :
    Within (request b word byte) b.sent b.cryptoSent.toNat (outcome b word byte) :=
  accounting (g.validInput word byte)

end Quic.FramesOut.Registered
