import Expected.QuicOnCloseHandoff

namespace Quic.OnClose
open Quic.Baseline (Address)
open Quic.Lookup (atByte)
open Quic.Put24.Contract (Profile)
variable {p : Profile}

def Listed (c : Data p) (x : Address) :=
  ∃ a v, (a,v) ∈ changes c ∧ ∃ i, i < 8 ∧ x = atByte a i

abbrev ByteView := Address → Option (BitVec 8)

/-- Every listed store and every untouched node byte have an explicit result. -/
structure Result (d : Data p) (initial final : ByteView) : Prop where
  updated : Exact d final
  others : ∀ x, d.d.b.ram.Contains x → ¬ Listed d x → final x = initial x

end Quic.OnClose
