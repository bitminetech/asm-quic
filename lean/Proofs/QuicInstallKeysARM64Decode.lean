import Expected.QuicInstallKeysARM64Program

namespace Quic.InstallKeys.ARM64
open Quic.InstallKeys.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 30).map (· * 4) ∧ armImage.length = 30 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.InstallKeys.ARM64
