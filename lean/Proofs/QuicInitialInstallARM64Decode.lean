import Expected.QuicInitialInstallARM64Program

namespace Quic.InitialInstall.ARM64
open Quic.InitialInstall.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries (win : Bool) :
    armSites = (List.range 79).map (· * 4) ∧ (armImage win).length = 79 * 4 := by
  cases win <;> decide +kernel

theorem decoded (win : Bool) : ∀ w ∈ words win, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  cases win <;> decide +kernel

end Quic.InitialInstall.ARM64
