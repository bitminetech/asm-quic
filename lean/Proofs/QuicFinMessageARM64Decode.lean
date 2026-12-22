import Expected.QuicFinMessageARM64Program

namespace Quic.FinMessage.ARM64
open Quic.FinMessage.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 25).map (· * 4) ∧ armImage.length = 25 * 4 := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.FinMessage.ARM64
