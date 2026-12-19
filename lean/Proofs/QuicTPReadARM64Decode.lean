import Expected.QuicTPReadARM64Program

namespace Quic.TPRead.ARM64
open Quic.TPRead.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 309).map (· * 4) ∧ armImage.length = 309 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.TPRead.ARM64
