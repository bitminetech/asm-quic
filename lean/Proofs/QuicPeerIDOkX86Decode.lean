import Expected.QuicPeerIDOkX86Program

namespace Quic.PeerIDOk.X86_64
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def alignedDecode (win : Bool) (off : Nat) : Bool :=
  let size := width off
  let raw := ((text win).drop off).take size
  match decode raw with
  | some i => 0 < size && size ≤ 15 && off + size ≤ (text win).length && i.len == size
  | none => false

theorem decoded (win : Bool) : ∀ off ∈ x86Sites, alignedDecode win off = true := by
  rw [← List.all_eq_true]
  cases win <;> decide +kernel

end Quic.PeerIDOk.X86_64
