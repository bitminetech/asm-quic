import Expected.QuicStreamTellX86Program

namespace Quic.StreamTell.X86_64
open Quic.StreamTell.Registered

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

private theorem decoded0 : ((x86Sites.drop 0).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded1 : ((x86Sites.drop 20).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded2 : ((x86Sites.drop 40).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded3 : ((x86Sites.drop 60).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded4 : ((x86Sites.drop 80).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded5 : ((x86Sites.drop 100).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded6 : ((x86Sites.drop 120).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded7 : ((x86Sites.drop 140).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded8 : ((x86Sites.drop 160).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded9 : ((x86Sites.drop 180).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded10 : ((x86Sites.drop 200).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded11 : ((x86Sites.drop 220).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded12 : ((x86Sites.drop 240).take 20).all alignedDecode = true := by
  decide +kernel

private theorem decoded13 : (x86Sites.drop 260).all alignedDecode = true := by
  decide +kernel

theorem decoded : ∀ off ∈ x86Sites, alignedDecode off = true := by
  rw [← List.all_eq_true]
  exact joinChecks decoded0 (joinChecks decoded1 (joinChecks decoded2 (joinChecks decoded3 (joinChecks decoded4 (joinChecks decoded5 (joinChecks decoded6 (joinChecks decoded7 (joinChecks decoded8 (joinChecks decoded9 (joinChecks decoded10 (joinChecks decoded11 (joinChecks decoded12 decoded13))))))))))))

end Quic.StreamTell.X86_64
