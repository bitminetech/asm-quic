import Expected.QuicDeriveSecretARM64Program

namespace Quic.DeriveSecret.ARM64
open Quic.DeriveSecret.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 28).map (· * 4) ∧ armImage.length = 28 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.DeriveSecret.ARM64
