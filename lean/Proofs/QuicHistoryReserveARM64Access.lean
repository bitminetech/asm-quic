import Proofs.QuicHistoryReserveARM64Decode

namespace Quic.HistoryReserve.ARM64
open Arm64
set_option maxRecDepth 40000
set_option maxHeartbeats 5500000

theorem accessForms : ∀ i : Fin words.length,
    (match instruction i.val with
     | .ldr _ _ _ _ (.UnscaledOffset _ _) | .ldr _ _ _ _ (.Offset _ _) | .ldp _ _ _ _ (.Offset _ _) |
       .ldp _ _ _ _ (.PostIndex _ _) | .str _ _ (.Offset _ _) |
       .stp _ _ _ (.Offset _ _) | .stp _ _ _ (.PreIndex _ _) => true
     | .ldr .. | .ldp .. | .str .. | .stp .. => false
     | _ => true) = true := by
  decide +kernel

theorem orderField : instruction 65 = .ldr .W32 .W32 false (.gpr 10) (.UnscaledOffset (.gpr 9) (-16)) :=
  by decide +kernel

end Quic.HistoryReserve.ARM64
