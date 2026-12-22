import Expected.QuicMaybeKeyUpdateX86Program

namespace Quic.MaybeKeyUpdate.X86_64
open Quic.MaybeKeyUpdate.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def alignedDecode (off : Nat) : Bool :=
  let size := width off
  let raw := (x86Image.drop off).take size
  match decode raw with
  | some i => 0 < size && size ≤ 15 && off + size ≤ x86Image.length && i.len == size
  | none => false

theorem decoded : ∀ off ∈ x86Sites, alignedDecode off = true := by
  rw [← List.all_eq_true]
  decide +kernel

end Quic.MaybeKeyUpdate.X86_64
