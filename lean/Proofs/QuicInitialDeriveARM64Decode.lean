import Expected.QuicInitialDeriveARM64Program

namespace Quic.InitialDerive.ARM64
open Quic.InitialDerive.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries (win : Bool) :
    armSites = (List.range 115).map (· * 4) ∧ (armImage win).length = 115 * 4 := by
  cases win <;> decide +kernel

theorem decoded (win : Bool) : ∀ w ∈ words win, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  cases win <;> decide +kernel

end Quic.InitialDerive.ARM64
