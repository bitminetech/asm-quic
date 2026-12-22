import Expected.QuicAppKeysARM64Program

namespace Quic.AppKeys.ARM64
open Quic.AppKeys.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 29).map (· * 4) ∧ armImage.length = 29 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.AppKeys.ARM64
