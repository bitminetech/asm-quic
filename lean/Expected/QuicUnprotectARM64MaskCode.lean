import Expected.QuicUnprotectARM64Route
import Expected.QuicMaskHeaderARM64

namespace Quic.Unprotect.ARM64
open Arm64 Quic.Baseline
open Quic.Random (offset)

structure MaskCode (base : Address) (s : State) : Prop where
  bound : (maskPC base).toNat + 68 ≤ 2^64
  image : Quic.MaskHeader.ARM64.HasImage (maskPC base) s.mem
  clear : ∀ i < 68, free s (offset (maskPC base) i)

end Quic.Unprotect.ARM64
