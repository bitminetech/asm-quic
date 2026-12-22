import Expected.QuicKeyUpdateARM64Program

namespace Quic.KeyUpdate.ARM64
open Quic.KeyUpdate.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 126).map (· * 4) ∧ armImage.length = 126 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.KeyUpdate.ARM64
