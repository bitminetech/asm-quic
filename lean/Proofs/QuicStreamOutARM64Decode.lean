import Expected.QuicStreamOutARM64Program

namespace Quic.StreamOut.ARM64
open Quic.StreamOut.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 316).map (· * 4) ∧ armImage.length = 316 * 4 := by
  decide +kernel

private theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

private theorem decoded0 : ((words.drop 0).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded1 : ((words.drop 18).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded2 : ((words.drop 36).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded3 : ((words.drop 54).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded4 : ((words.drop 72).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded5 : ((words.drop 90).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded6 : ((words.drop 108).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded7 : ((words.drop 126).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded8 : ((words.drop 144).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded9 : ((words.drop 162).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded10 : ((words.drop 180).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded11 : ((words.drop 198).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded12 : ((words.drop 216).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded13 : ((words.drop 234).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded14 : ((words.drop 252).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded15 : ((words.drop 270).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded16 : ((words.drop 288).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded17 : (words.drop 306).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  exact joinChecks decoded0 (joinChecks decoded1 (joinChecks decoded2 (joinChecks decoded3 (joinChecks decoded4 (joinChecks decoded5 (joinChecks decoded6 (joinChecks decoded7 (joinChecks decoded8 (joinChecks decoded9 (joinChecks decoded10 (joinChecks decoded11 (joinChecks decoded12 (joinChecks decoded13 (joinChecks decoded14 (joinChecks decoded15 (joinChecks decoded16 (decoded17)))))))))))))))))

end Quic.StreamOut.ARM64
