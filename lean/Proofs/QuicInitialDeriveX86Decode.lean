import Expected.QuicInitialDeriveX86Program

namespace Quic.InitialDerive.X86_64
open Quic.InitialDerive.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def alignedDecode (win : Bool) (off : Nat) : Bool :=
  let size := width off
  let raw := ((x86Image win).drop off).take size
  match decode raw with
  | some i => 0 < size && size ≤ 15 && off + size ≤ (x86Image win).length && i.len == size
  | none => false

theorem decoded (win : Bool) : ∀ off ∈ x86Sites, alignedDecode win off = true := by
  rw [← List.all_eq_true]
  cases win <;> decide +kernel

end Quic.InitialDerive.X86_64
