import Expected.QuicMaybeKeyUpdateARM64Program

namespace Quic.MaybeKeyUpdate.ARM64
open Quic.MaybeKeyUpdate.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 43).map (· * 4) ∧ armImage.length = 43 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.MaybeKeyUpdate.ARM64
