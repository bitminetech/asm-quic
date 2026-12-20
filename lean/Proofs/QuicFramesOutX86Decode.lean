import Expected.QuicFramesOutX86Program

namespace Quic.FramesOut.X86_64
open Quic.FramesOut.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def alignedDecode (off : Nat) : Bool :=
  let size := width off
  let raw := (x86Image.drop off).take size
  match decode raw with
  | some i => 0 < size && size ≤ 15 && off + size ≤ x86Image.length && i.len == size
  | none => false

private theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

private theorem decoded0 : ((x86Sites.drop 0).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded1 : ((x86Sites.drop 30).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded2 : ((x86Sites.drop 60).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded3 : ((x86Sites.drop 90).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded4 : ((x86Sites.drop 120).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded5 : ((x86Sites.drop 150).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded6 : ((x86Sites.drop 180).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded7 : ((x86Sites.drop 210).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded8 : ((x86Sites.drop 240).take 30).all alignedDecode = true := by
  decide +kernel

private theorem decoded9 : (x86Sites.drop 270).all alignedDecode = true := by
  decide +kernel

theorem decoded : ∀ off ∈ x86Sites, alignedDecode off = true := by
  rw [← List.all_eq_true]
  exact joinChecks decoded0 (joinChecks decoded1 (joinChecks decoded2 (joinChecks decoded3 (joinChecks decoded4 (joinChecks decoded5 (joinChecks decoded6 (joinChecks decoded7 (joinChecks decoded8 (decoded9)))))))))

end Quic.FramesOut.X86_64
