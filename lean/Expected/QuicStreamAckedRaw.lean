import Expected.QuicStreamAckedMotion

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile Load)

/-- An unannotated finite computation. Child transitions cover the raw ISA
    execution through their first return, with no child contract as a premise. -/
inductive Path {S : Type} (step : S → S → Prop) : S → S → Prop where
  | refl (s : S) : Path step s s
  | next {s t u : S} (one : step s t) (rest : Path step t u) : Path step s u

def Location {pr : Profile} {l : Load pr} (p : Buffers) (d : Children l)
    (pc link : Option Address) : Option Site → Prop
  | none => ∃ v, pc = some v ∧ (p.code pr).Contains v
  | some k => pc = some (d.load k).actualEntry ∧ link = some (continuation (d.load k))

end Quic.StreamAcked.Registered
