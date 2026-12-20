import Expected.QuicTPReadARM64Program

namespace Quic.TPRead.ARM64
open Quic.TPRead.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 309).map (· * 4) ∧ armImage.length = 309 * 4 := by
  decide +kernel

private theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

private theorem decoded0 : ((words.drop 0).take 52).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded1 : ((words.drop 52).take 52).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded2 : ((words.drop 104).take 52).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded3 : ((words.drop 156).take 52).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded4 : ((words.drop 208).take 52).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

private theorem decoded5 : (words.drop 260).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded : ∀ w ∈ words, (Arm64.decode w).isSome = true := by
  rw [← List.all_eq_true]
  exact joinChecks decoded0 (joinChecks decoded1 (joinChecks decoded2 (joinChecks decoded3 (joinChecks decoded4 decoded5))))

end Quic.TPRead.ARM64
