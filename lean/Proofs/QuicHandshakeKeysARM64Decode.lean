import Expected.QuicHandshakeKeysARM64Program

namespace Quic.HandshakeKeys.ARM64
open Quic.HandshakeKeys.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 44).map (· * 4) ∧ armImage.length = 44 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.HandshakeKeys.ARM64
