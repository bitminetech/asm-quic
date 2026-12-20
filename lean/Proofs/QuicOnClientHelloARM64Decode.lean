import Proofs.QuicOnClientHelloARM64Encodings

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

private theorem decoded18 : ((words.drop 324).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded19 : ((words.drop 342).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded20 : ((words.drop 360).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded21 : ((words.drop 378).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded22 : ((words.drop 396).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded23 : ((words.drop 414).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded24 : ((words.drop 432).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded25 : ((words.drop 450).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded26 : ((words.drop 468).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded27 : ((words.drop 486).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded28 : (words.drop 504).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  exact joinChecks decoded0 (joinChecks decoded1 (joinChecks decoded2 (joinChecks decoded3 (joinChecks decoded4 (joinChecks decoded5 (joinChecks decoded6 (joinChecks decoded7 (joinChecks decoded8 (joinChecks decoded9 (joinChecks decoded10 (joinChecks decoded11 (joinChecks decoded12 (joinChecks decoded13 (joinChecks decoded14 (joinChecks decoded15 (joinChecks decoded16 (joinChecks decoded17 (joinChecks decoded18 (joinChecks decoded19 (joinChecks decoded20 (joinChecks decoded21 (joinChecks decoded22 (joinChecks decoded23 (joinChecks decoded24 (joinChecks decoded25 (joinChecks decoded26 (joinChecks decoded27 decoded28)))))))))))))))))))))))))))

end Quic.OnClientHello.ARM64
