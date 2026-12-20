import Expected.QuicStreamFrameX86Program

namespace Quic.StreamFrame.X86_64
open Quic.StreamFrame.Registered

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

private theorem decoded0 : ((x86Sites.drop 0).take 68).all alignedDecode = true := by
  decide +kernel

private theorem decoded1 : (x86Sites.drop 68).all alignedDecode = true := by
  decide +kernel

theorem decoded : ∀ off ∈ x86Sites, alignedDecode off = true := by
  rw [← List.all_eq_true]
  exact joinChecks decoded0 (decoded1)

end Quic.StreamFrame.X86_64
