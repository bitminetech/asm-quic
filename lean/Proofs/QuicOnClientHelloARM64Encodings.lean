import Expected.QuicOnClientHelloARM64Program

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem boundaries :
    armSites = (List.range 514).map (· * 4) ∧ armImage.length = 514 * 4 := by
  decide +kernel

theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

theorem decoded0 : ((words.drop 0).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded1 : ((words.drop 18).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded2 : ((words.drop 36).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded3 : ((words.drop 54).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded4 : ((words.drop 72).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded5 : ((words.drop 90).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded6 : ((words.drop 108).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded7 : ((words.drop 126).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded8 : ((words.drop 144).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded9 : ((words.drop 162).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded10 : ((words.drop 180).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded11 : ((words.drop 198).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded12 : ((words.drop 216).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded13 : ((words.drop 234).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded14 : ((words.drop 252).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded15 : ((words.drop 270).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded16 : ((words.drop 288).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

theorem decoded17 : ((words.drop 306).take 18).all (fun w => (Arm64.decode w).isSome) = true := by
  decide +kernel

end Quic.OnClientHello.ARM64
