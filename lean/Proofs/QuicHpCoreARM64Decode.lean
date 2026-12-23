import Expected.QuicHpCoreARM64Program

namespace Quic.HpCore.ARM64
open Quic.HpCore.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries (win : Bool) :
    armSites = (List.range 39).map (· * 4) ∧ (armImage win).length = 39 * 4 := by
  cases win <;> decide +kernel

theorem decoded (win : Bool) : ∀ w ∈ words win, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  cases win <;> decide +kernel

end Quic.HpCore.ARM64
